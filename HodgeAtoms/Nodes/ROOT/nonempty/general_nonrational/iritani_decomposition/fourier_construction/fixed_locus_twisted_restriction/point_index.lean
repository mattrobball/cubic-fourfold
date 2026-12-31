module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.convex_vanishing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change.family_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.two_term_index_complex
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change.chart_fibre_vanishing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.derived_dual_total_left_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.api

public noncomputable section

namespace HodgeAtoms

open Stack
attribute [local instance] smallEtaleHasDerivedCategory

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf MonoidalCategory MonoidalClosed
open AlgebraicGeometry Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

attribute [local instance] _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor
attribute [local irreducible] Sheaf.moduleDirectImage Sheaf.modulePullback

set_option backward.isDefEq.respectTransparency false

local notation "ℂₛ" => Spec (CommRingCat.of ℂ)
local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Oet[" X "]" => ringCatSheaf (Ret[X])
set_option quotPrecheck false in
local notation "ModEt[" X "]" => SheafOfModules.{1} (Oet[X])
set_option quotPrecheck false in
local notation "Der[" X "]" => DerivedCategory (DifferentialStackModules X)
set_option quotPrecheck false in
local notation "Pt₀" => (⟨schemeStack ℂₛ, 𝟙 (schemeStack ℂₛ).toSchPseudofunctor⟩ : StackOver ℂₛ)

/-- The dual of an object for two closed structures on one monoidal category is the same. -/
@[blueprint "HodgeAtoms.nonempty_internalDual_iso"]
theorem nonempty_internalDual_iso {A : Type*} [Category A] [MonoidalCategory A]
    (h₁ h₂ : MonoidalClosed A) (X : A) :
    Nonempty ((letI := h₁; (ihom X).obj (𝟙_ A)) ≅ (letI := h₂; (ihom X).obj (𝟙_ A))) :=
  ⟨(Adjunction.rightAdjointUniq (h₁.closed X).adj (h₂.closed X).adj).app (𝟙_ A)⟩

/-- A last isomorphism after a functor can be removed from an isomorphism. -/
@[blueprint "HodgeAtoms.isIso_comp_map_of_isIso_comp_map_comp"]
theorem isIso_comp_map_of_isIso_comp_map_comp {A B : Type*} [Category A] [Category B] (F : A ⥤ B)
    {W : B} {X Y Z : A} (a : W ⟶ F.obj X) (b : X ⟶ Y) (c : Y ⟶ Z) [IsIso c]
    (h : IsIso (a ≫ F.map (b ≫ c))) : IsIso (a ≫ F.map b) := by
  rw [F.map_comp, ← Category.assoc] at h
  exact IsIso.of_isIso_comp_right _ (F.map c)

/-- Let a complex on a stack have a representative by bundles in degrees zero and one, and let its
derived pullback be a bundle in degree zero. Then the pullback of its derived dual has no homology in
degree minus one. -/
@[blueprint "HodgeAtoms.isZero_homology_pullback_dual_of_bundle"]
theorem isZero_homology_pullback_dual_of_bundle {M T : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom T M) (hM : IsDeligneMumford M) (hT : IsDeligneMumford T)
    (K : Der[M]) (D : CochainComplex (ModEt[M]) ℤ)
    (hD0 : ∀ i : ℤ, (i < 0 ∨ 1 < i) → IsZero (D.X i))
    (hDfree : ∀ i : ℤ, 0 ≤ i → i ≤ 1 → SheafOfModules.isFiniteLocallyFree (Oet[M]) (D.X i))
    (eKD : K ≅ DerivedCategory.Q.obj D)
    (W : DifferentialStackModules T) (hW : SheafOfModules.isFiniteLocallyFree (Oet[T]) W)
    (e : (dmStackDerivedPullback p hM hT).obj K ≅
      (DerivedCategory.singleFunctor (DifferentialStackModules T) 0).obj W) :
    letI := (derivedSheafMonoidalClosed (Ret[M])).some
    IsZero ((DerivedCategory.homologyFunctor _ (-1)).obj
      ((dmStackDerivedPullback p hM hT).obj ((ihom K).obj (𝟙_ Der[M])))) := by
  obtain ⟨ePull⟩ := totalLeftPullback_derivedDual_of_bounded_finite_locally_free
    (Ret[M]) (Ret[T]) (inducedEtaleRingedToposMorphism p hM hT) D 0 1 hD0 hDfree
  obtain ⟨eClosed⟩ := nonempty_internalDual_iso
    ((derivedSheafMonoidalClosed (Ret[M])).some)
    (derivedSheafMonoidalClosedData (Ret[M])) K
  obtain ⟨eClosedT⟩ := nonempty_internalDual_iso
    (derivedSheafMonoidalClosedData (Ret[T]))
    ((derivedSheafMonoidalClosed (Ret[T])).some)
    ((DerivedCategory.singleFunctor (DifferentialStackModules T) 0).obj W)
  obtain ⟨eD⟩ := qrrSingleDualIso T W hW
  have key : Nonempty ((dmStackDerivedPullback p hM hT).obj
      (letI := (derivedSheafMonoidalClosed (Ret[M])).some
       (ihom K).obj (𝟙_ Der[M])) ≅
      (DerivedCategory.singleFunctor (DifferentialStackModules T) 0).obj
        ((ihom W).obj (𝟙_ (DifferentialStackModules T)))) := by
    refine ⟨(dmStackDerivedPullback p hM hT).mapIso (eClosed ≪≫
      (letI := derivedSheafMonoidalClosedData (Ret[M])
       ((MonoidalClosed.internalHom.flip).obj (𝟙_ Der[M])).mapIso eKD.symm.op)) ≪≫ ?_⟩
    rw [dmStackDerivedPullback_eq p hM hT]
    refine ePull ≪≫ ?_
    letI := derivedSheafMonoidalClosedData (Ret[T])
    refine ((MonoidalClosed.internalHom.flip).obj (𝟙_ Der[T])).mapIso
      (e.symm ≪≫ eqToIso (by rw [dmStackDerivedPullback_eq p hM hT]) ≪≫
        (Sheaf.ringedToposTotalLeftPullback (Ret[M]) (Ret[T])
          (inducedEtaleRingedToposMorphism p hM hT)).mapIso eKD).op ≪≫ ?_
    exact eClosedT ≪≫ eD.symm
  obtain ⟨k⟩ := key
  refine IsZero.of_iso ?_ ((DerivedCategory.homologyFunctor _ (-1)).mapIso k)
  exact (DerivedCategory.isGE_iff _ 0).mp (by infer_instance) (-1) (by decide)

/-- Let the pullback of the first term of a resolution by two acyclic bundles be fibre acyclic on
the family over a complex point. Then the index complex of that term has a representative by bundles
in degrees zero and one, and its pullback to the point is a bundle in degree zero. -/
@[blueprint "HodgeAtoms.exists_index_bundle_of_fibreAcyclic"]
theorem exists_index_bundle_of_fibreAcyclic
    {C M : StackOver ℂₛ} {Y : Over ℂₛ}
    (π : StackOver.Hom C M) (f : StackInGroupoids.Hom C.X (schemeStack Y.left))
    (hC : IsDeligneMumford C.X) (hM : IsDeligneMumford M.X)
    (hProper : IsProperStack π.left)
    (hFlatFP : IsRepresentableWith (HoldsViaSome (@Flat ⊓ @LocallyOfFinitePresentation)) π.left)
    (hFibre : ∀ (k : Type) [Field k] [IsAlgClosed k]
      (s : StackInGroupoids.Hom (schemeStack (Spec (.of k))) M.X),
      ∃ (R : SpaceRep π.left s) (D : Scheme.{0}) (d : D ⟶ Spec (.of k))
        (e : R.space ≅ yoneda.obj D),
        e.hom ≫ yoneda.map d = R.toBase ∧ IsProper d ∧ topologicalKrullDim D ≤ 1 ∧
          IsZero ((Scheme.Modules.cohomologyFunctor D 1).obj (SheafOfModules.unit D.ringCatSheaf)))
    (S : ShortComplex (ModEt[schemeStack Y.left])) (hS : S.ShortExact)
    (hV : SheafOfModules.isFiniteLocallyFree (Oet[schemeStack Y.left]) S.X₁)
    (hA : SheafOfModules.isFiniteLocallyFree (Oet[schemeStack Y.left]) S.X₂)
    (hB : SheafOfModules.isFiniteLocallyFree (Oet[schemeStack Y.left]) S.X₃)
    (genA : S.X₂.GeneratingSections) (hGenA : genA.IsFiniteType)
    (genB : S.X₃.GeneratingSections) (hGenB : genB.IsFiniteType)
    (p : StackInGroupoids.Hom (Pt₀).X M.X) (hT : IsDeligneMumford (Pt₀).X)
    (hac : StackFibreAcyclic (pulledFamily (B := Pt₀) π p)
      (dmStackFibreProduct_isDeligneMumford π.left p hC hM hT) hT
      ((Sheaf.modulePullback (Ret[C.X]) (Ret[(pulledSource (B := Pt₀) π p).X])
        (inducedEtaleRingedToposMorphism
          (TauCeti.Stack.twoFiberProduct.fst.{1, 0} π.left p) hC
          (dmStackFibreProduct_isDeligneMumford π.left p hC hM hT))).obj
        ((Sheaf.modulePullback (Ret[schemeStack Y.left]) (Ret[C.X])
          (inducedEtaleRingedToposMorphism f (schemeStack_isDeligneMumford Y.left) hC)).obj
            S.X₁))) :
    let K : Der[M.X] := (unboundedTotalDirectImage (inducedEtaleRingedToposMorphism π.left hM hC)).obj
      ((DerivedCategory.singleFunctor (DifferentialStackModules C.X) 0).obj
        ((Sheaf.modulePullback (Ret[schemeStack Y.left]) (Ret[C.X])
          (inducedEtaleRingedToposMorphism f (schemeStack_isDeligneMumford Y.left) hC)).obj S.X₁))
    (∃ D : CochainComplex (ModEt[M.X]) ℤ,
      (∀ i : ℤ, (i < 0 ∨ 1 < i) → IsZero (D.X i)) ∧
      (∀ i : ℤ, 0 ≤ i → i ≤ 1 → SheafOfModules.isFiniteLocallyFree (Oet[M.X]) (D.X i)) ∧
      Nonempty (K ≅ DerivedCategory.Q.obj D)) ∧
    ∃ W : DifferentialStackModules (Pt₀).X,
      SheafOfModules.isFiniteLocallyFree (Oet[(Pt₀).X]) W ∧
      Nonempty ((dmStackDerivedPullback p hM hT).obj K ≅
        (DerivedCategory.singleFunctor (DifferentialStackModules (Pt₀).X) 0).obj W) := by
  intro K
  have hTT := twoTermIndexComplex π f hC hM hProper hFlatFP hFibre S hS hV hA hB genA hGenA
    genB hGenB
  obtain ⟨hPE, -, -, -, iA, iB, iV, hbc⟩ := hTT
  have hP2 := (hPE S.X₂ (Set.mem_insert _ _)).1
  have hP3 := (hPE S.X₃ (Set.mem_insert_of_mem _ (Set.mem_singleton _))).1
  have hbc1 := (hbc (ℂₛ) p).1
  have hfinV := chartModulePullbackFiniteLocallyFree (Ret[schemeStack Y.left]) (Ret[C.X])
    (inducedEtaleRingedToposMorphism f (schemeStack_isDeligneMumford Y.left) hC) hV
  have hfinG := pulledFamily_pullback_finite (B := Pt₀) π hC hM hT _ hfinV p
  obtain ⟨data⟩ := stackAcyclicPushforwardBaseChange (pulledFamily (B := Pt₀) π p)
    (dmStackFibreProduct_isDeligneMumford π.left p hC hM hT) hT
    (isProperStack_pulledFamily (B := Pt₀) π p hProper)
    (isRepresentableWith_pulledFamily (B := Pt₀) π p hFlatFP)
    (pulledFamily_fibre (B := Pt₀) π p hFibre)
  have e0 := data.iDeg0 _ hfinG hac
  have hW := data.finite _ hfinG hac
  rw [pulledFamily_left] at e0 hW
  -- the index complex pulled back to the point is a bundle in degree zero
  have h := isIso_comp_map_of_isIso_comp_map_comp _ _ _ _ hbc1
  have e2 := (@asIso _ _ _ _ _ h) ≪≫ e0.symm

  -- the two-term complex computing the index
  let δ := (Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism π.left hM hC)).map
    ((Sheaf.modulePullback (Ret[schemeStack Y.left]) (Ret[C.X])
      (inducedEtaleRingedToposMorphism f (schemeStack_isDeligneMumford Y.left) hC)).map S.g)
  have h01 : (ComplexShape.up ℤ).Rel 0 1 := rfl
  have hDfree : ∀ i : ℤ, 0 ≤ i → i ≤ 1 →
      SheafOfModules.isFiniteLocallyFree (Oet[M.X]) ((HomologicalComplex.double δ h01).X i) := by
    intro i h0 h1
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact (SheafOfModules.isFiniteLocallyFree (Oet[M.X])).prop_of_iso
        (HomologicalComplex.doubleXIso₀ δ h01).symm hP2
    · exact (SheafOfModules.isFiniteLocallyFree (Oet[M.X])).prop_of_iso
        (HomologicalComplex.doubleXIso₁ δ h01 (by decide)).symm hP3
  refine ⟨⟨HomologicalComplex.double δ h01, fun i hi =>
    HomologicalComplex.isZero_double_X δ h01 i (by omega) (by omega), hDfree, ⟨iV⟩⟩, ?_⟩
  exact ⟨_, hW, ⟨e2⟩⟩

end HodgeAtoms
