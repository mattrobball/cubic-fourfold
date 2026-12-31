module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.affine_cotangent_base_change_chain_iso
import StacksFrontier.CategoryTheory.Homology.HomFromMapDouble
import StacksFrontier.RingTheory.NaiveCotangent.LocalizationBaseAndTarget

public section
open CategoryTheory TensorProduct
universe u
namespace HodgeAtoms

/-- The cotangent map from the extended complex needs no invertibility assumption. -/
theorem exists_cotangent_target_map
    {R R' L L' : Type u} [CommRing R] [CommRing R'] [CommRing L] [CommRing L']
    [Algebra R L] [Algebra R' L'] [Algebra R R'] [Algebra L L'] [Algebra R L']
    [IsScalarTower R R' L']
    (Q : Algebra.Extension.{u} R L) (Q' : Algebra.Extension.{u} R' L') (h : Q.Hom Q') :
    let hRel : (ComplexShape.up ℤ).Rel (-1) 0 := by simp
    let dQ := ModuleCat.ofHom Q.cotangentComplex
    let dQ' := ModuleCat.ofHom Q'.cotangentComplex
    ∃ V : (cochainComplexExtendScalars L L').obj (HomologicalComplex.double dQ hRel) ⟶
        HomologicalComplex.double dQ' hRel,
      V.f 0 = (ModuleCat.extendScalars (algebraMap L L')).map
          (HomologicalComplex.doubleXIso₁ dQ hRel (by decide)).hom ≫
        (ModuleCat.extendScalarsAlgebraMapIso (S := L') (ModuleCat.of L Q.CotangentSpace)).hom ≫
        ModuleCat.ofHom ((Algebra.Extension.CotangentSpace.map h).liftBaseChange L') ≫
        (HomologicalComplex.doubleXIso₁ dQ' hRel (by decide)).inv ∧
      V.f (-1) = (ModuleCat.extendScalars (algebraMap L L')).map
          (HomologicalComplex.doubleXIso₀ dQ hRel).hom ≫
        (ModuleCat.extendScalarsAlgebraMapIso (S := L') (ModuleCat.of L Q.Cotangent)).hom ≫
        ModuleCat.ofHom ((Algebra.Extension.Cotangent.map h).liftBaseChange L') ≫
        (HomologicalComplex.doubleXIso₀ dQ' hRel).inv := by
  intro hRel dQ dQ'
  let F := ModuleCat.extendScalars (algebraMap L L')
  let Y := HomologicalComplex.double dQ' hRel
  let a := ModuleCat.ofHom ((Algebra.Extension.Cotangent.map h).liftBaseChange L')
  let b := ModuleCat.ofHom ((Algebra.Extension.CotangentSpace.map h).liftBaseChange L')
  let m : F.obj (ModuleCat.of L Q.Cotangent) ⟶ Y.X (-1) :=
    (ModuleCat.extendScalarsAlgebraMapIso (S := L') _).hom ≫ a ≫
      (HomologicalComplex.doubleXIso₀ dQ' hRel).inv
  let n : F.obj (ModuleCat.of L Q.CotangentSpace) ⟶ Y.X 0 :=
    (ModuleCat.extendScalarsAlgebraMapIso (S := L') _).hom ≫ b ≫
      (HomologicalComplex.doubleXIso₁ dQ' hRel (by decide)).inv
  have ha : a ≫ dQ' = ModuleCat.ofHom (dQ.hom.baseChange L') ≫ b := by
    apply ModuleCat.hom_ext
    exact Stacks.NaiveCotangent.cotangentComplex_comp_liftBaseChange_cotangentMap h
  have comm : m ≫ Y.d (-1) 0 = F.map dQ ≫ n := by
    dsimp only [m, n, Y, F]
    rw [HomologicalComplex.double_d dQ' hRel (by decide),
      ModuleCat.extendScalarsAlgebraMapIso_hom_naturality_assoc]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, reassoc_of% ha]
  have hz : ∀ j : ℤ, (ComplexShape.up ℤ).Rel 0 j → n ≫ Y.d 0 j = 0 := by
    intro j hj
    simp at hj
    exact (HomologicalComplex.isZero_double_X dQ' hRel j (by omega) (by omega)).eq_of_tgt _ _
  refine ⟨Stacks.HomologicalComplex.homFromMapDouble F dQ hRel (by decide) m n comm hz, ?_, ?_⟩
  · exact Stacks.HomologicalComplex.homFromMapDouble_f₁ F dQ hRel (by decide) m n comm hz
  · exact Stacks.HomologicalComplex.homFromMapDouble_f₀ F dQ hRel (by decide) m n comm hz

/-- The comparison maps commute with the two-step base change of the source
and the ordinary cotangent map on the target. -/
@[blueprint "cotangent_lift_square"]
theorem cotangent_lift_square
    {R R' K K' L L' : Type u} [CommRing R] [CommRing R'] [CommRing K] [CommRing K']
    [CommRing L] [CommRing L']
    [Algebra R K] [Algebra R L] [Algebra K L] [IsScalarTower R K L]
    [Algebra R' K'] [Algebra R' L'] [Algebra K' L'] [IsScalarTower R' K' L']
    [Algebra R R'] [Algebra K K'] [Algebra L L'] [Algebra R K'] [Algebra R L']
    [IsScalarTower R R' K'] [IsScalarTower R R' L']
    (P : Algebra.Extension.{u} R K) (P' : Algebra.Extension.{u} R' K')
    (Q : Algebra.Extension.{u} R L) (Q' : Algebra.Extension.{u} R' L')
    (g : P.Hom P') (h : Q.Hom Q') (φ : P.Hom Q) (φ' : P'.Hom Q')
    (u₀ : ModuleCat.of K' (K' ⊗[K] P.CotangentSpace) ≅ ModuleCat.of K' P'.CotangentSpace)
    (hu₀ : u₀.hom =
      ModuleCat.ofHom ((Algebra.Extension.CotangentSpace.map g).liftBaseChange K'))
    (u₁ : ModuleCat.of K' (K' ⊗[K] P.Cotangent) ≅ ModuleCat.of K' P'.Cotangent)
    (hu₁ : u₁.hom = ModuleCat.ofHom ((Algebra.Extension.Cotangent.map g).liftBaseChange K'))
    (τ₀ : ModuleCat.of L' (L' ⊗[K'] (K' ⊗[K] P.CotangentSpace)) ≅
      ModuleCat.of L' (L' ⊗[L] (L ⊗[K] P.CotangentSpace)))
    (hτ₀ : ∀ m : P.CotangentSpace, τ₀.hom ((1 : L') ⊗ₜ[K'] ((1 : K') ⊗ₜ[K] m)) =
      (1 : L') ⊗ₜ[L] ((1 : L) ⊗ₜ[K] m))
    (τ₁ : ModuleCat.of L' (L' ⊗[K'] (K' ⊗[K] P.Cotangent)) ≅
      ModuleCat.of L' (L' ⊗[L] (L ⊗[K] P.Cotangent)))
    (hτ₁ : ∀ m : P.Cotangent, τ₁.hom ((1 : L') ⊗ₜ[K'] ((1 : K') ⊗ₜ[K] m)) =
      (1 : L') ⊗ₜ[L] ((1 : L) ⊗ₜ[K] m))
    (hc₀ : ∀ m : P.CotangentSpace, Algebra.Extension.CotangentSpace.map h
        (Algebra.Extension.CotangentSpace.map φ m) =
      Algebra.Extension.CotangentSpace.map φ' (Algebra.Extension.CotangentSpace.map g m))
    (hc₁ : ∀ m : P.Cotangent, Algebra.Extension.Cotangent.map h
        (Algebra.Extension.Cotangent.map φ m) =
      Algebra.Extension.Cotangent.map φ' (Algebra.Extension.Cotangent.map g m)) :
    let hRel : (ComplexShape.up ℤ).Rel (-1) 0 := by simp
    let dP := ModuleCat.ofHom (P.cotangentComplex.baseChange L)
    let dP' := ModuleCat.ofHom (P'.cotangentComplex.baseChange L')
    let dQ := ModuleCat.ofHom Q.cotangentComplex
    let dQ' := ModuleCat.ofHom Q'.cotangentComplex
    ∀ (W : (cochainComplexExtendScalars L L').obj (HomologicalComplex.double dP hRel) ≅
        HomologicalComplex.double dP' hRel)
      (V : (cochainComplexExtendScalars L L').obj (HomologicalComplex.double dQ hRel) ⟶
        HomologicalComplex.double dQ' hRel),
      HomologicalComplex.Hom.isoApp W 0 =
        ModuleCat.extendScalarsAlgebraMapIso (S := L') ((HomologicalComplex.double dP hRel).X 0) ≪≫
          (((HomologicalComplex.doubleXIso₁ dP hRel (by decide)).symm.toLinearEquiv.baseChange
              L L' _ _).toModuleIso.symm ≪≫ τ₀.symm ≪≫
            (u₀.toLinearEquiv.baseChange K' L' _ _).toModuleIso ≪≫
            (HomologicalComplex.doubleXIso₁ dP' hRel (by decide)).symm) →
      HomologicalComplex.Hom.isoApp W (-1) =
        ModuleCat.extendScalarsAlgebraMapIso (S := L')
            ((HomologicalComplex.double dP hRel).X (-1)) ≪≫
          (((HomologicalComplex.doubleXIso₀ dP hRel).symm.toLinearEquiv.baseChange
              L L' _ _).toModuleIso.symm ≪≫ τ₁.symm ≪≫
            (u₁.toLinearEquiv.baseChange K' L' _ _).toModuleIso ≪≫
            (HomologicalComplex.doubleXIso₀ dP' hRel).symm) →
      V.f 0 = (ModuleCat.extendScalars (algebraMap L L')).map
          (HomologicalComplex.doubleXIso₁ dQ hRel (by decide)).hom ≫
        (ModuleCat.extendScalarsAlgebraMapIso (S := L') (ModuleCat.of L Q.CotangentSpace)).hom ≫
        ModuleCat.ofHom ((Algebra.Extension.CotangentSpace.map h).liftBaseChange L') ≫
        (HomologicalComplex.doubleXIso₁ dQ' hRel (by decide)).inv →
      V.f (-1) = (ModuleCat.extendScalars (algebraMap L L')).map
          (HomologicalComplex.doubleXIso₀ dQ hRel).hom ≫
        (ModuleCat.extendScalarsAlgebraMapIso (S := L') (ModuleCat.of L Q.Cotangent)).hom ≫
        ModuleCat.ofHom ((Algebra.Extension.Cotangent.map h).liftBaseChange L') ≫
        (HomologicalComplex.doubleXIso₀ dQ' hRel).inv →
      ∀ (f₀ : HomologicalComplex.double dP hRel ⟶ HomologicalComplex.double dQ hRel),
      (HomologicalComplex.doubleXIso₀ dP hRel).inv ≫ f₀.f (-1) ≫
          (HomologicalComplex.doubleXIso₀ dQ hRel).hom =
        ModuleCat.ofHom ((Algebra.Extension.Cotangent.map φ).liftBaseChange L) →
      (HomologicalComplex.doubleXIso₁ dP hRel (by decide)).inv ≫ f₀.f 0 ≫
          (HomologicalComplex.doubleXIso₁ dQ hRel (by decide)).hom =
        ModuleCat.ofHom ((Algebra.Extension.CotangentSpace.map φ).liftBaseChange L) →
      ∀ (f₁ : HomologicalComplex.double dP' hRel ⟶ HomologicalComplex.double dQ' hRel),
      (HomologicalComplex.doubleXIso₀ dP' hRel).inv ≫ f₁.f (-1) ≫
          (HomologicalComplex.doubleXIso₀ dQ' hRel).hom =
        ModuleCat.ofHom ((Algebra.Extension.Cotangent.map φ').liftBaseChange L') →
      (HomologicalComplex.doubleXIso₁ dP' hRel (by decide)).inv ≫ f₁.f 0 ≫
          (HomologicalComplex.doubleXIso₁ dQ' hRel (by decide)).hom =
        ModuleCat.ofHom ((Algebra.Extension.CotangentSpace.map φ').liftBaseChange L') →
      (cochainComplexExtendScalars L L').map f₀ ≫ V = W.hom ≫ f₁ := by
  intro hRel dP dP' dQ dQ' W V hW₀ hW₁ hV₀ hV₁ f₀ hf₁ hf₀ f₁ hf₁' hf₀'
  have hw : ∀ i, W.hom.f i = (HomologicalComplex.Hom.isoApp W i).hom := fun _ => rfl
  apply HomologicalComplex.Hom.ext
  funext j
  by_cases h₁ : j = -1
  · subst j
    rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, hV₁, hw, hW₁]
    refine affineFactorIso_square (M := ModuleCat.of K P.Cotangent) u₁
      (HomologicalComplex.doubleXIso₀ dP hRel).symm
      (HomologicalComplex.doubleXIso₀ dP' hRel).symm τ₁ hτ₁
      (HomologicalComplex.doubleXIso₀ dQ hRel) (HomologicalComplex.doubleXIso₀ dQ' hRel)
      _ _ _ _ _ hf₁ hf₁' ?_
    intro m
    rw [hu₁]
    simp only [ModuleCat.hom_ofHom, LinearMap.liftBaseChange_tmul, one_smul, hc₁]
  by_cases h₀ : j = 0
  · subst j
    rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, hV₀, hw, hW₀]
    refine affineFactorIso_square (M := ModuleCat.of K P.CotangentSpace) u₀
      (HomologicalComplex.doubleXIso₁ dP hRel (by decide)).symm
      (HomologicalComplex.doubleXIso₁ dP' hRel (by decide)).symm τ₀ hτ₀
      (HomologicalComplex.doubleXIso₁ dQ hRel (by decide))
      (HomologicalComplex.doubleXIso₁ dQ' hRel (by decide)) _ _ _ _ _ hf₀ hf₀' ?_
    intro m
    rw [hu₀]
    simp only [ModuleCat.hom_ofHom, LinearMap.liftBaseChange_tmul, one_smul, hc₀]
  exact (HomologicalComplex.isZero_double_X dQ' hRel j h₁ h₀).eq_of_tgt _ _

end HodgeAtoms
