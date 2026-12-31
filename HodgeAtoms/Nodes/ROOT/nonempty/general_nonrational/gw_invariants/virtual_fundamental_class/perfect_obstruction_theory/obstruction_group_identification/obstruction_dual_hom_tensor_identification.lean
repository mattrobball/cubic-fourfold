module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification_public.dmModulePullbackObj
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.monoidal_internal_dual_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_sheaf_monoidal_closed_public.derivedSheafMonoidalClosed
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_base_change_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.hasAffineNodalSchemeCharts
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.source_site_pullbacks
import TauCeti.Algebra.Category.ModuleCat.Sheaf.FinitePresentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification.obstruction_dual_hom_tensor_projection_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification.obstruction_dual_hom_tensor_dualizable
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.singlePullbackIsIsoOfFiniteLocallyFree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_pullback_coherence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image.triangulatedness

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf MonoidalCategory AlgebraicGeometry
open TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

attribute [local instance] HasDerivedCategory.standard _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Der[" X "]" => DerivedCategory (DifferentialStackModules X)

universe u

/-- Generic Hom identification: morphisms from an object isomorphic to the dual of `Y`
into `Jc` are the same as morphisms from the unit into the pushforward of `Z`, given the
projection isomorphism for `Y` and an adjunction. -/
private def homEquivOfDualIsoAux {C D : Type*} [Category* C] [Category* D]
    [MonoidalCategory C] [MonoidalCategory D] [BraidedCategory C]
    [Preadditive C] [Preadditive D]
    {F : C ⥤ D} [F.Monoidal] {R : D ⥤ C} [R.Additive] (adj : F ⊣ R)
    {Y D' W Jc : C} [ExactPairing D' Y] [(tensorLeft Y).Additive]
    [(tensorLeft D').Additive] {Z : D}
    (eLG : W ≅ D') (eproj : Y ⊗ Jc ≅ R.obj Z) :
    (W ⟶ Jc) ≃+ (𝟙_ D ⟶ Z) := by
  haveI : ExactPairing Y D' := BraidedCategory.exactPairing_swap D' Y
  refine AddEquiv.mk' (Equiv.trans
    (⟨fun x => eLG.inv ≫ x, fun x => eLG.hom ≫ x,
      fun x => by simp only [← Category.assoc, Iso.hom_inv_id, Category.id_comp],
      fun x => by simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp]⟩ :
      (W ⟶ Jc) ≃ (D' ⟶ Jc))
    (Equiv.trans
    (⟨fun x => (tensorLeftAdjunction Y D').homEquiv (𝟙_ C) Jc ((ρ_ D').hom ≫ x),
      fun y => (ρ_ D').inv ≫ ((tensorLeftAdjunction Y D').homEquiv (𝟙_ C) Jc).symm y,
      fun x => by
        simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp,
          Equiv.symm_apply_apply],
      fun y => by
        simp only [← Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.id_comp,
          Equiv.apply_symm_apply]⟩ : (D' ⟶ Jc) ≃ (𝟙_ C ⟶ Y ⊗ Jc))
    (Equiv.trans
    (⟨fun x => x ≫ eproj.hom, fun x => x ≫ eproj.inv,
      fun x => by simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id],
      fun x => by simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]⟩ :
      (𝟙_ C ⟶ Y ⊗ Jc) ≃ (𝟙_ C ⟶ R.obj Z))
    (⟨fun x => (Functor.Monoidal.εIso F).hom ≫ (adj.homEquiv (𝟙_ C) Z).symm x,
      fun y => adj.homEquiv (𝟙_ C) Z ((Functor.Monoidal.εIso F).inv ≫ y),
      fun x => by
        simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp,
          Equiv.apply_symm_apply],
      fun y => by
        simp only [← Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.id_comp,
          Equiv.symm_apply_apply]⟩ : (𝟙_ C ⟶ R.obj Z) ≃ (𝟙_ D ⟶ Z))))) ?_
  intro x y
  have hsymm_add : ∀ {X : C} {Z : D} (a b : X ⟶ R.obj Z),
      (adj.homEquiv X Z).symm (a + b) =
        (adj.homEquiv X Z).symm a + (adj.homEquiv X Z).symm b := by
    intro X Z a b
    apply (adj.homEquiv X Z).injective
    rw [Equiv.apply_symm_apply, Adjunction.homEquiv_apply, Functor.map_add,
      Preadditive.comp_add, ← Adjunction.homEquiv_apply, ← Adjunction.homEquiv_apply,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  simp only [Equiv.trans_apply, Equiv.coe_fn_mk, Adjunction.homEquiv_apply, hsymm_add,
    Functor.map_comp, Functor.map_add, Preadditive.add_comp, Preadditive.comp_add,
    Category.assoc]

/-- The dual base-change comparison at a test, extracted as an isomorphism between the
pullback of the internal dual of the pushforward from `U` and the internal dual of the
base-changed pushforward. -/
private theorem dualBaseChangeIsoAux {S : Scheme.{0}} {moduli : StackOver S}
    {U Y' : StackInGroupoids.{0}}
    (π : StackInGroupoids.Hom U moduli.X) (F : StackInGroupoids.Hom U Y')
    (hM : IsDeligneMumford moduli.X) (hU : IsDeligneMumford U) (hY : IsDeligneMumford Y')
    (TYder : Der[Y'])
    (hBC : ∀ (T : Over S) (g : StackOver.Hom (schemeOverStack T) moduli),
      let T' := schemeStack T.left
      let g' : StackInGroupoids.Hom T' moduli.X := g.left
      let P := twoFibreProductStack π g'
      let r : StackInGroupoids.Hom P U := TauCeti.Stack.twoFiberProduct.fst π g'
      let πT : StackInGroupoids.Hom P T' := TauCeti.Stack.twoFiberProduct.snd π g'
      let f : StackInGroupoids.Hom P Y' := r.vcomp F
      let hT := schemeStack_isDeligneMumford T.left
      let hP := dmStackFibreProduct_isDeligneMumford π g' hU hM hT
      let RT := unboundedTotalDirectImage (inducedEtaleRingedToposMorphism πT hT hP)
      let pullbackComp := dmEtaleDerivedPullbackCoherence.{0}.choose_spec.choose
        hY hU hP F r
      let V := (dmStackDerivedPullback F hY hU).obj TYder
      let baseChange :=
        (dmDerivedBaseChangeComparison π g' hU hM hT hP).app V ≫
          RT.map (pullbackComp.inv.app TYder)
      let Lg := dmStackDerivedPullback g' hM hT
      letI := (derivedSheafMonoidalClosed (Ret[moduli.X])).some
      letI := (derivedSheafMonoidalClosed (Ret[T'])).some
      letI : Lg.Braided := pullback_symmetric_monoidal _ _
        (inducedEtaleRingedToposMorphism g' hM hT)
      ∃ hBC : IsIso baseChange,
        haveI := hBC
        IsIso (monoidalInternalDualComparison Lg
            ((unboundedTotalDirectImage
              (inducedEtaleRingedToposMorphism π hM hU)).obj V) ≫
          (MonoidalClosed.pre (inv baseChange)).app (𝟙_ Der[T']))) :
    ∀ (T : Over S) (g : StackOver.Hom (schemeOverStack T) moduli),
      let T' := schemeStack T.left
      let g' : StackInGroupoids.Hom T' moduli.X := g.left
      let P := twoFibreProductStack π g'
      let r : StackInGroupoids.Hom P U := TauCeti.Stack.twoFiberProduct.fst π g'
      let πT : StackInGroupoids.Hom P T' := TauCeti.Stack.twoFiberProduct.snd π g'
      let f : StackInGroupoids.Hom P Y' := r.vcomp F
      let hT := schemeStack_isDeligneMumford T.left
      let hP := dmStackFibreProduct_isDeligneMumford π g' hU hM hT
      let RT := unboundedTotalDirectImage (inducedEtaleRingedToposMorphism πT hT hP)
      let Lg := dmStackDerivedPullback g' hM hT
      let Lf := dmStackDerivedPullback f hY hP
      letI := (derivedSheafMonoidalClosed (Ret[moduli.X])).some
      letI := (derivedSheafMonoidalClosed (Ret[T'])).some
      letI : Lg.Braided := pullback_symmetric_monoidal _ _
        (inducedEtaleRingedToposMorphism g' hM hT)
      Nonempty (Lg.obj ((ihom ((unboundedTotalDirectImage (inducedEtaleRingedToposMorphism π hM hU)).obj ((dmStackDerivedPullback F hY hU).obj TYder))).obj (𝟙_ Der[moduli.X])) ≅
        (ihom (RT.obj (Lf.obj TYder))).obj (𝟙_ Der[T'])) := by
  intro T g
  obtain ⟨hBCiso, hdualiso⟩ := hBC T g
  haveI := hBCiso
  haveI := hdualiso
  letI : MonoidalClosed (Der[moduli.X]) :=
    (derivedSheafMonoidalClosed (Ret[moduli.X])).some
  letI : MonoidalClosed (Der[schemeStack T.left]) :=
    (derivedSheafMonoidalClosed (Ret[schemeStack T.left])).some
  letI : (dmStackDerivedPullback g.left hM (schemeStack_isDeligneMumford T.left)).Braided := pullback_symmetric_monoidal _ _
    (inducedEtaleRingedToposMorphism g.left hM (schemeStack_isDeligneMumford T.left))
  exact ⟨asIso (monoidalInternalDualComparison _ _ ≫
    (MonoidalClosed.pre (@inv _ _ _ _ _ hBCiso)).app _)⟩

/-- The derived pullback of `TYder` along the base-changed `F` is the single complex of
the ordinary pullback of `A`, since `A` is finite locally free. -/
private theorem singlePullbackIsoAux {S : Scheme.{0}} {moduli : StackOver S}
    {U Y' : StackInGroupoids.{0}}
    (π : StackInGroupoids.Hom U moduli.X) (F : StackInGroupoids.Hom U Y')
    (hM : IsDeligneMumford moduli.X) (hU : IsDeligneMumford U) (hY : IsDeligneMumford Y')
    (A : DifferentialStackModules Y') (TYder : Der[Y'])
    (hAfin : SheafOfModules.isFiniteLocallyFree
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing Y'.toSchPseudofunctor)) A)
    (hSingle : Nonempty ((DerivedCategory.singleFunctor (DifferentialStackModules Y') 0).obj A ≅
      TYder)) :
    ∀ (T : Over S) (g : StackOver.Hom (schemeOverStack T) moduli),
      let T' := schemeStack T.left
      let g' : StackInGroupoids.Hom T' moduli.X := g.left
      let P := twoFibreProductStack π g'
      let r : StackInGroupoids.Hom P U := TauCeti.Stack.twoFiberProduct.fst π g'
      let πT : StackInGroupoids.Hom P T' := TauCeti.Stack.twoFiberProduct.snd π g'
      let f : StackInGroupoids.Hom P Y' := r.vcomp F
      let hT := schemeStack_isDeligneMumford T.left
      let hP := dmStackFibreProduct_isDeligneMumford π g' hU hM hT
      let RT := unboundedTotalDirectImage (inducedEtaleRingedToposMorphism πT hT hP)
      let Lg := dmStackDerivedPullback g' hM hT
      let Lf := dmStackDerivedPullback f hY hP
      Nonempty (Lf.obj TYder ≅
        (DerivedCategory.singleFunctor (DifferentialStackModules P) 0).obj
          (dmModulePullbackObj hY hP f A)) := by
  intro T g T' g' P r πT f hT hP RT Lg Lf
  have hSingleIso := hSingle.some
  haveI : IsIso (ringedToposSinglePullbackComparison
      (inducedEtaleRingedToposMorphism f hY hP) 0 A) :=
    singlePullbackIsIsoOfFiniteLocallyFree _ _ _ A hAfin
  exact ⟨Lf.mapIso hSingleIso.symm ≪≫
    asIso (ringedToposSinglePullbackComparison
      (inducedEtaleRingedToposMorphism f hY hP) 0 A)⟩

/-- Dual transport: combining the dual base-change isomorphism, the single-complex
identification, and dualizability of the pushed-forward coefficient, the derived
pullback of `E` is isomorphic to a left dual of that pushforward. -/
private theorem dualTransportIsoAux {S : Scheme.{0}} {moduli : StackOver S}
    {U Y' : StackInGroupoids.{0}}
    (π : StackInGroupoids.Hom U moduli.X) (F : StackInGroupoids.Hom U Y')
    (hM : IsDeligneMumford moduli.X) (hU : IsDeligneMumford U) (hY : IsDeligneMumford Y')
    (E : Der[moduli.X]) (A : DifferentialStackModules Y') (TYder : Der[Y'])
    (K : Der[moduli.X])
    (hK : Nonempty (K ≅ ((unboundedTotalDirectImage (inducedEtaleRingedToposMorphism π hM hU)).obj ((dmStackDerivedPullback F hY hU).obj TYder))))
    (hDualE : letI := (derivedSheafMonoidalClosed (Ret[moduli.X])).some
      Nonempty (E ≅ (ihom K).obj (𝟙_ Der[moduli.X]))) :
    ∀ (T : Over S) (g : StackOver.Hom (schemeOverStack T) moduli),
      let T' := schemeStack T.left
      let g' : StackInGroupoids.Hom T' moduli.X := g.left
      let P := twoFibreProductStack π g'
      let r : StackInGroupoids.Hom P U := TauCeti.Stack.twoFiberProduct.fst π g'
      let πT : StackInGroupoids.Hom P T' := TauCeti.Stack.twoFiberProduct.snd π g'
      let f : StackInGroupoids.Hom P Y' := r.vcomp F
      let hT := schemeStack_isDeligneMumford T.left
      let hP := dmStackFibreProduct_isDeligneMumford π g' hU hM hT
      let RT := unboundedTotalDirectImage (inducedEtaleRingedToposMorphism πT hT hP)
      let Lg := dmStackDerivedPullback g' hM hT
      let Lf := dmStackDerivedPullback f hY hP
      letI := (derivedSheafMonoidalClosed (Ret[moduli.X])).some
      letI := (derivedSheafMonoidalClosed (Ret[T'])).some
      Nonempty (Lg.obj ((ihom ((unboundedTotalDirectImage (inducedEtaleRingedToposMorphism π hM hU)).obj ((dmStackDerivedPullback F hY hU).obj TYder))).obj (𝟙_ Der[moduli.X])) ≅
        (ihom (RT.obj (Lf.obj TYder))).obj (𝟙_ Der[T'])) →
      Nonempty (Lf.obj TYder ≅
        (DerivedCategory.singleFunctor (DifferentialStackModules P) 0).obj
          (dmModulePullbackObj hY hP f A)) →
      (∃ D' : Der[T'], Nonempty (ExactPairing D'
        (RT.obj ((DerivedCategory.singleFunctor (DifferentialStackModules P) 0).obj
          (dmModulePullbackObj hY hP f A))))) →
      ∃ D' : Der[T'], ∃ _ : Lg.obj E ≅ D', Nonempty (ExactPairing D'
        (RT.obj ((DerivedCategory.singleFunctor (DifferentialStackModules P) 0).obj
          (dmModulePullbackObj hY hP f A)))) := by
  intro T g T' g' P r πT f hT hP RT Lg Lf hdual e2' hpair
  letI : MonoidalClosed (Der[moduli.X]) :=
    (derivedSheafMonoidalClosed (Ret[moduli.X])).some
  letI : MonoidalClosed (Der[T']) :=
    (derivedSheafMonoidalClosed (Ret[T'])).some
  have hKiso := hK.some
  have hEiso := hDualE.some
  have e2 := e2'.some
  have e1 : Lg.obj E ≅ (ihom (RT.obj (Lf.obj TYder))).obj (𝟙_ Der[T']) :=
    Lg.mapIso hEiso ≪≫
      Lg.mapIso (asIso ((MonoidalClosed.pre hKiso.inv).app (𝟙_ Der[moduli.X]))) ≪≫
      hdual.some
  obtain ⟨D', ⟨hpair'⟩⟩ := hpair
  haveI := hpair'
  have eLG : Lg.obj E ≅ D' :=
    e1 ≪≫ (asIso ((MonoidalClosed.pre (RT.mapIso e2).hom).app (𝟙_ Der[T']))).symm ≪≫
      TauCeti.ihomUnitIso D' _
  exact ⟨D', eLG, ⟨hpair'⟩⟩

/-- Packaging: at an affine test, the derived pullback of `E` is isomorphic to a left
dual of the pushed-forward finite locally free coefficient, that pushforward is
dualizable, and the projection isomorphism for the coefficient holds. -/
private theorem dualPackagingAux {S : Scheme.{0}} {moduli : StackOver S}
    {U Y' : StackInGroupoids.{0}}
    (π : StackInGroupoids.Hom U moduli.X) (F : StackInGroupoids.Hom U Y')
    (hM : IsDeligneMumford moduli.X) (hU : IsDeligneMumford U) (hY : IsDeligneMumford Y')
    (E : Der[moduli.X]) (A : DifferentialStackModules Y') (TYder : Der[Y'])
    (K : Der[moduli.X])
    (hK : Nonempty (K ≅ (((unboundedTotalDirectImage (inducedEtaleRingedToposMorphism π hM hU)).obj ((dmStackDerivedPullback F hY hU).obj TYder)))))
    (hDualE : letI := (derivedSheafMonoidalClosed (Ret[moduli.X])).some
      Nonempty (E ≅ (ihom K).obj (𝟙_ Der[moduli.X])))
    (hAfin : SheafOfModules.isFiniteLocallyFree
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing Y'.toSchPseudofunctor)) A)
    (hSingle : Nonempty ((DerivedCategory.singleFunctor (DifferentialStackModules Y') 0).obj A ≅
      TYder))
    (hBC : ∀ (T : Over S) (g : StackOver.Hom (schemeOverStack T) moduli),
      let T' := schemeStack T.left
      let g' : StackInGroupoids.Hom T' moduli.X := g.left
      let P := twoFibreProductStack π g'
      let r : StackInGroupoids.Hom P U := TauCeti.Stack.twoFiberProduct.fst π g'
      let πT : StackInGroupoids.Hom P T' := TauCeti.Stack.twoFiberProduct.snd π g'
      let f : StackInGroupoids.Hom P Y' := r.vcomp F
      let hT := schemeStack_isDeligneMumford T.left
      let hP := dmStackFibreProduct_isDeligneMumford π g' hU hM hT
      let RT := unboundedTotalDirectImage (inducedEtaleRingedToposMorphism πT hT hP)
      let pullbackComp := dmEtaleDerivedPullbackCoherence.{0}.choose_spec.choose
        hY hU hP F r
      let V := (dmStackDerivedPullback F hY hU).obj TYder
      let baseChange :=
        (dmDerivedBaseChangeComparison π g' hU hM hT hP).app V ≫
          RT.map (pullbackComp.inv.app TYder)
      let Lg := dmStackDerivedPullback g' hM hT
      letI := (derivedSheafMonoidalClosed (Ret[moduli.X])).some
      letI := (derivedSheafMonoidalClosed (Ret[T'])).some
      letI : Lg.Braided := pullback_symmetric_monoidal _ _
        (inducedEtaleRingedToposMorphism g' hM hT)
      ∃ hBC : IsIso baseChange,
        haveI := hBC
        IsIso (monoidalInternalDualComparison Lg
            ((unboundedTotalDirectImage
              (inducedEtaleRingedToposMorphism π hM hU)).obj V) ≫
          (MonoidalClosed.pre (inv baseChange)).app (𝟙_ Der[T'])))
    (hCharts : hasAffineNodalSchemeCharts π) :
    ∀ (T : Over S) [IsAffine T.left] (g : StackOver.Hom (schemeOverStack T) moduli)
      (J : DifferentialStackModules (schemeStack T.left))
      (_hJ : SheafOfModules.isQuasicoherent
        (TauCeti.SheafOfModules.ringCatSheaf (Ret[schemeStack T.left])) J) (i : ℤ),
      let T' := schemeStack T.left
      let g' : StackInGroupoids.Hom T' moduli.X := g.left
      let P := twoFibreProductStack π g'
      let r : StackInGroupoids.Hom P U := TauCeti.Stack.twoFiberProduct.fst π g'
      let πT : StackInGroupoids.Hom P T' := TauCeti.Stack.twoFiberProduct.snd π g'
      let f : StackInGroupoids.Hom P Y' := r.vcomp F
      let hT := schemeStack_isDeligneMumford T.left
      let hP := dmStackFibreProduct_isDeligneMumford π g' hU hM hT
      let RT := unboundedTotalDirectImage (inducedEtaleRingedToposMorphism πT hT hP)
      let Lg := dmStackDerivedPullback g' hM hT
      let Lf := dmStackDerivedPullback f hY hP
      ∃ D' : Der[T'], ∃ _ : Lg.obj E ≅ D',
        Nonempty (ExactPairing D'
          (RT.obj ((DerivedCategory.singleFunctor (DifferentialStackModules P) 0).obj
            (dmModulePullbackObj hY hP f A)))) ∧
        Nonempty (RT.obj ((DerivedCategory.singleFunctor (DifferentialStackModules P) 0).obj
            (dmModulePullbackObj hY hP f A)) ⊗
          (DerivedCategory.singleFunctor (DifferentialStackModules T') (-i)).obj J ≅
          RT.obj ((DerivedCategory.singleFunctor (DifferentialStackModules P) (-i)).obj
            (dmModulePullbackObj hY hP f A ⊗ dmModulePullbackObj hT hP πT J))) := by
  intro T _ g J _hJ i
  have hA := dualTransportIsoAux π F hM hU hY E A TYder K hK hDualE T g
    (dualBaseChangeIsoAux π F hM hU hY TYder hBC T g)
    (singlePullbackIsoAux π F hM hU hY A TYder hAfin hSingle T g)
    (obstructionDualHomTensorPushforwardDualizable π F hM hU hY A hAfin hCharts T g)
  have hA1 := Classical.choose_spec hA
  exact ⟨Classical.choose hA, Classical.choose hA1, Classical.choose_spec hA1,
    obstructionDualHomTensorProjectionIso π F hM hU hY A hAfin hCharts T g J _hJ i⟩

/-- The unbounded total direct image is additive, being the total right derived
functor of the degreewise additive module direct image. -/
private theorem unboundedTotalDirectImage_additiveAux {C D : Type u} [SmallCategory C]
    [SmallCategory D] {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {R : Sheaf J CommRingCat.{u}} {S : Sheaf K CommRingCat.{u}}
    (φ : Sheaf.RingedToposMorphism R S)
    [HasDerivedCategory (SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf S))]
    [HasDerivedCategory (SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf R))]
    [_hAdd : (Sheaf.moduleDirectImage φ).Additive] :
    (unboundedTotalDirectImage φ).Additive := by
  obtain ⟨hAdd, hDerived, hTri⟩ := unboundedTotalDirectImage_isTriangulated φ
  haveI := hAdd
  haveI := hDerived
  haveI := hTri
  refine ⟨fun {X Y} f g => ?_⟩
  show ((((CategoryTheory.Sheaf.moduleDirectImage φ).mapHomologicalComplex
      (ComplexShape.up ℤ) ⋙ DerivedCategory.Q).totalRightDerived DerivedCategory.Q
      (HomologicalComplex.quasiIso (SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf S))
        (ComplexShape.up ℤ))).map (f + g)) = _
  rw [Functor.map_add]
  rfl

/-- Tensoring with a closed object in a preadditive monoidal category with binary
biproducts is additive, since it is a left adjoint. -/
private theorem tensorLeft_additiveAux {C : Type*} [Category* C] [MonoidalCategory C]
    [Preadditive C] [Limits.HasFiniteBiproducts C] [Limits.HasBinaryBiproducts C]
    (X : C) [Closed X] :
    (tensorLeft X).Additive := by
  haveI : (tensorLeft X).IsLeftAdjoint := inferInstance
  haveI : (tensorLeft X).PreservesZeroMorphisms := inferInstance
  haveI : CategoryTheory.Limits.PreservesBinaryBiproducts (tensorLeft X) :=
    CategoryTheory.Limits.preservesBinaryBiproducts_of_preservesBinaryCoproducts
      (tensorLeft X)
  exact Functor.additive_of_preservesBinaryBiproducts _

/-- Final assembly: from the dual isomorphism, dualizability, and the projection
isomorphism at a test, build the degreewise Hom equivalence via the derived
adjunction. -/
private def homAssemblyAux {S : Scheme.{0}} {moduli : StackOver S}
    {U Y' : StackInGroupoids.{0}}
    (π : StackInGroupoids.Hom U moduli.X) (F : StackInGroupoids.Hom U Y')
    (hM : IsDeligneMumford moduli.X) (hU : IsDeligneMumford U) (hY : IsDeligneMumford Y')
    (E : Der[moduli.X]) (A : DifferentialStackModules Y') :
    ∀ (T : Over S) (g : StackOver.Hom (schemeOverStack T) moduli)
      (J : DifferentialStackModules (schemeStack T.left)) (i : ℤ),
      let T' := schemeStack T.left
      let g' : StackInGroupoids.Hom T' moduli.X := g.left
      let P := twoFibreProductStack π g'
      let r : StackInGroupoids.Hom P U := TauCeti.Stack.twoFiberProduct.fst π g'
      let πT : StackInGroupoids.Hom P T' := TauCeti.Stack.twoFiberProduct.snd π g'
      let f : StackInGroupoids.Hom P Y' := r.vcomp F
      let hT := schemeStack_isDeligneMumford T.left
      let hP := dmStackFibreProduct_isDeligneMumford π g' hU hM hT
      let RT := unboundedTotalDirectImage (inducedEtaleRingedToposMorphism πT hT hP)
      let Lg := dmStackDerivedPullback g' hM hT
      let Lf := dmStackDerivedPullback f hY hP
      ∀ {D' : Der[T']} (_ : Lg.obj E ≅ D')
        [ExactPairing D' (RT.obj ((DerivedCategory.singleFunctor
          (DifferentialStackModules P) 0).obj (dmModulePullbackObj hY hP f A)))]
        (_ : RT.obj ((DerivedCategory.singleFunctor (DifferentialStackModules P) 0).obj
            (dmModulePullbackObj hY hP f A)) ⊗
          (DerivedCategory.singleFunctor (DifferentialStackModules T') (-i)).obj J ≅
          RT.obj ((DerivedCategory.singleFunctor (DifferentialStackModules P) (-i)).obj
            (dmModulePullbackObj hY hP f A ⊗ dmModulePullbackObj hT hP πT J))),
        (Lg.obj E ⟶ (DerivedCategory.singleFunctor (DifferentialStackModules T') (-i)).obj J) ≃+
        (𝟙_ Der[P] ⟶ (DerivedCategory.singleFunctor (DifferentialStackModules P) (-i)).obj
          (dmModulePullbackObj hY hP f A ⊗ dmModulePullbackObj hT hP πT J)) := by
  intro T g J i T' g' P r πT f hT hP RT Lg Lf D' eLG hpair eproj
  haveI := hpair
  haveI : RT.Additive := unboundedTotalDirectImage_additiveAux _
  have adjT := (Sheaf.derivedPullbackDirectImageAdjunction (Ret[T']) (Ret[P])
    (inducedEtaleRingedToposMorphism πT hT hP)).derivedAdj
  letI : MonoidalClosed (Der[T']) := (derivedSheafMonoidalClosed (Ret[T'])).some
  haveI : (tensorLeft (RT.obj ((DerivedCategory.singleFunctor
      (DifferentialStackModules P) 0).obj
      (dmModulePullbackObj hY hP f A)))).Additive := tensorLeft_additiveAux _
  haveI : (tensorLeft D').Additive := tensorLeft_additiveAux _
  exact @homEquivOfDualIsoAux (Der[T']) (Der[P]) _ _ _ _ _ _ _
    (Sheaf.ringedToposTotalLeftPullback (Ret[T']) (Ret[P])
      (inducedEtaleRingedToposMorphism πT hT hP))
    (Sheaf.pullback_symmetric_monoidal (Ret[T']) (Ret[P])
      (inducedEtaleRingedToposMorphism πT hT hP)).toMonoidal
    RT _
    adjT
    (RT.obj ((DerivedCategory.singleFunctor (DifferentialStackModules P) 0).obj
      (dmModulePullbackObj hY hP f A))) D' (Lg.obj E)
    ((DerivedCategory.singleFunctor (DifferentialStackModules T') (-i)).obj J) _ _ _
    ((DerivedCategory.singleFunctor (DifferentialStackModules P) (-i)).obj
      (dmModulePullbackObj hY hP f A ⊗ dmModulePullbackObj hT hP πT J))
    eLG eproj

/-- Under dual, single, base-change and nodal-chart projection hypotheses, the degreewise
obstruction Ext groups identify with the coefficient cohomology groups. -/
@[blueprint "obstruction_dual_hom_tensor_identification"]
theorem obstructionDualHomTensorIdentification
    {S : Scheme.{0}} {moduli : StackOver S} {U Y' : StackInGroupoids.{0}}
    (π : StackInGroupoids.Hom U moduli.X) (F : StackInGroupoids.Hom U Y')
    (hM : IsDeligneMumford moduli.X) (hU : IsDeligneMumford U) (hY : IsDeligneMumford Y')
    (E : Der[moduli.X]) (A : DifferentialStackModules Y')
    (TYder : Der[Y']) (K : Der[moduli.X])
    (hK : Nonempty (K ≅ (unboundedTotalDirectImage
      (inducedEtaleRingedToposMorphism π hM hU)).obj
        ((dmStackDerivedPullback F hY hU).obj TYder)))
    (hAfin : SheafOfModules.isFiniteLocallyFree
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing Y'.toSchPseudofunctor)) A)
    (hSingle : Nonempty ((DerivedCategory.singleFunctor (DifferentialStackModules Y') 0).obj A ≅
      TYder))
    (hDualE : letI := (derivedSheafMonoidalClosed (Ret[moduli.X])).some
      Nonempty (E ≅ (ihom K).obj (𝟙_ Der[moduli.X])))
    (hBC : ∀ (T : Over S) (g : StackOver.Hom (schemeOverStack T) moduli),
      let T' := schemeStack T.left
      let g' : StackInGroupoids.Hom T' moduli.X := g.left
      let P := twoFibreProductStack π g'
      let r : StackInGroupoids.Hom P U := TauCeti.Stack.twoFiberProduct.fst π g'
      let πT : StackInGroupoids.Hom P T' := TauCeti.Stack.twoFiberProduct.snd π g'
      let f : StackInGroupoids.Hom P Y' := r.vcomp F
      let hT := schemeStack_isDeligneMumford T.left
      let hP := dmStackFibreProduct_isDeligneMumford π g' hU hM hT
      let RT := unboundedTotalDirectImage (inducedEtaleRingedToposMorphism πT hT hP)
      let pullbackComp := dmEtaleDerivedPullbackCoherence.{0}.choose_spec.choose
        hY hU hP F r
      let V := (dmStackDerivedPullback F hY hU).obj TYder
      let baseChange :=
        (dmDerivedBaseChangeComparison π g' hU hM hT hP).app V ≫
          RT.map (pullbackComp.inv.app TYder)
      let Lg := dmStackDerivedPullback g' hM hT
      letI := (derivedSheafMonoidalClosed (Ret[moduli.X])).some
      letI := (derivedSheafMonoidalClosed (Ret[T'])).some
      letI : Lg.Braided := pullback_symmetric_monoidal _ _
        (inducedEtaleRingedToposMorphism g' hM hT)
      ∃ hBC : IsIso baseChange,
        haveI := hBC
        IsIso (monoidalInternalDualComparison Lg
            ((unboundedTotalDirectImage
              (inducedEtaleRingedToposMorphism π hM hU)).obj V) ≫
          (MonoidalClosed.pre (inv baseChange)).app (𝟙_ Der[T'])))
    (hCharts : hasAffineNodalSchemeCharts π) :
    Nonempty (DmObstructionGroupEquivalences (moduli := moduli) π F hM hU hY E A) := by
  refine ⟨{ equivAt := fun T _ g J _hJ i => ?_ }⟩
  have hD := dualPackagingAux π F hM hU hY E A TYder K hK hDualE hAfin hSingle hBC
    hCharts T g J _hJ i
  set D' := Classical.choose hD with hD'def
  have hD1 := Classical.choose_spec hD
  have eLG := Classical.choose hD1
  haveI hpairInt := (Classical.choose_spec hD1).1.some
  have eproj := (Classical.choose_spec hD1).2.some
  exact homAssemblyAux π F hM hU hY E A T g J i eLG eproj

end HodgeAtoms.Stack
