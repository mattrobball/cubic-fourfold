module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.marked_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_qc_transport
import StacksFrontier.CategoryTheory.Sites.Cohomology.StrictlyPerfect.MapOutOfAConstantComplex
import StacksFrontier.Homology.PseudoCoherentRelative.TildeReflect
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.CategoryTheory.Adjunction.FullyFaithful
public import Mathlib.RingTheory.Flat.LocallyFree

import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorExteriorSymmetricConstruction
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite HomologicalComplex
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.SchemeEtaleZariski
namespace HodgeAtoms.Stack

theorem coneSpecialization_counitEpi {C D : Type*} [Category* C] [Category* D]
    {L : C ⥤ D} {G : D ⥤ C} (adj : L ⊣ G) [IsIso adj.unit]
    {A B : D} (f : A ⟶ B) [Epi f] [IsIso (adj.counit.app A)] [IsIso (adj.counit.app B)] :
    Epi (G.map f) := by
  have : L.Faithful := adj.fullyFaithfulLOfIsIsoUnit.faithful
  apply Stacks.CategoryTheory.Functor.epi_of_epi_map_of_faithful L
  have h : L.map (G.map f) ≫ adj.counit.app B = adj.counit.app A ≫ f := adj.counit.naturality f
  rw [show L.map (G.map f) = (adj.counit.app A ≫ f) ≫ inv (adj.counit.app B) by
    rw [← h, Category.assoc, IsIso.hom_inv_id, Category.comp_id]]
  infer_instance

set_option backward.isDefEq.respectTransparency false in
theorem coneSpecialization_chartEpi {U : Scheme.{0}} [IsAffine U]
    {A M : DifferentialStackModules (schemeStack U)}
    (ha : A.IsQuasicoherent) (hm : M.IsQuasicoherent) (f : A ⟶ M) [Epi f]
    (A₁ M₁ : U.Modules)
    (bA : uliftModulePresheaf.{1} U.ringCatSheaf.obj A₁.val ≅ schemeEtaleZariskiModulePresheaf U A)
    (bM : uliftModulePresheaf.{1} U.ringCatSheaf.obj M₁.val ≅ schemeEtaleZariskiModulePresheaf U M)
    (u : Γ(A₁, ⊤) →ₗ[Γ(U, ⊤)] Γ(M₁, ⊤)) :
    let G := Sheaf.moduleDirectImage.{1} (etaleZariskiRingedToposMorphism U)
    let V := op (AsSmall.up.obj (⊤ : U.Opens))
    (∀ x y, (G.map f).val.app V (bA.hom.app (op ⊤) (ULift.up x)) =
      bM.hom.app (op ⊤) (ULift.up y) → u x = y) → Function.Surjective u := by
  intro G V hu
  let e := structureSheafComparison (schemeStack U)
  let F := SheafOfModules.restrictScalars.{1} e.inv
  have : F.IsEquivalence := Stacks.SheafOfModules.isEquivalence_restrictScalars_inv e
  let O := structureSheaf (schemeStack U).toSchPseudofunctor
  let L := associatedSheafFunctor O (schemeEtaleIdentity_isTerminal' U)
  let J := op (schemeEtaleObj U (𝟙 U))
  let G' := SheafOfModules.evaluation O J
  let adj : L ⊣ G' := associatedSheafAdjunction O (schemeEtaleIdentity_isTerminal' U)
  have : IsIso adj.unit := associatedSheaf_unit_isIso_of_affine
  have : L.Faithful := adj.fullyFaithfulLOfIsIsoUnit.faithful
  have : IsIso (adj.counit.app (F.obj A)) :=
    associatedSheaf_counit_isIso_of_qc_affine _ (isQuasicoherent_restrictScalars_of_iso e.symm ha)
  have : IsIso (adj.counit.app (F.obj M)) :=
    associatedSheaf_counit_isIso_of_qc_affine _ (isQuasicoherent_restrictScalars_of_iso e.symm hm)
  have h := coneSpecialization_counitEpi adj (F.map f)
  have hs : Function.Surjective (f.val.app J) :=
    (ModuleCat.epi_iff_surjective (G'.map (F.map f))).mp h
  obtain ⟨i⟩ := regularSpecialization_topIso U
  obtain ⟨_,hk⟩ := regularSpecialization_modelSections U i
  obtain ⟨a,ea,_⟩ := hk A A₁ bA
  obtain ⟨m,em,_⟩ := hk M M₁ bM
  intro y
  obtain ⟨z,hz⟩ := hs (m y)
  obtain ⟨x,rfl⟩ := a.surjective z
  let t := (G.map f).val.app V (bA.hom.app (op ⊤) (ULift.up x))
  let y' : Γ(M₁, ⊤) := (bM.inv.app (op ⊤) t).down
  have hy : t = bM.hom.app (op ⊤) (ULift.up y') :=
    (Stacks.PresheafOfModules.iso_hom_app_inv_apply bM _ t).symm
  refine ⟨x,(hu x y' hy).trans (m.injective ?_)⟩
  rw [← hz, ea, em]
  exact (regularSpecialization_modelNaturality U i f _ _ hy).symm

set_option quotPrecheck false in
local notation "TopChart" S =>
  (zariskiRestrictionSiteFunctor (schemeStack S).toSchPseudofunctor S
    ((schemeEtaleComparisonFunctor S).obj (Scheme.Etale.mk (𝟙 S))).object.v
    ((schemeEtaleComparisonFunctor S).obj (Scheme.Etale.mk (𝟙 S))).object.isEtale).obj ⊤

set_option backward.isDefEq.respectTransparency false in
theorem coneSpecialization_strictSections
    {U : Scheme.{0}} [IsAffine U]
    {A B : DifferentialStackModules (schemeStack U)}
    {Y Y₀ : Type 1} (d : Y → Y₀)
    (s : Y → A.val.obj (op (TopChart U))) (s₀ : Y₀ → B.val.obj (op (TopChart U)))
    {M₁ J N₁ : U.Modules} (a : M₁ ≅ J) (f : M₁ ⟶ N₁)
    (hm : M₁.IsQuasicoherent) (hn : N₁.IsQuasicoherent) :
    let G := Sheaf.moduleDirectImage.{1} (etaleZariskiRingedToposMorphism U)
    let V := op (AsSmall.up.obj (⊤ : U.Opens))
    let F := normalChartEtaleModule U
    let M := F.obj M₁
    let N := F.obj N₁
    let uD := eqToIso (Sheaf.moduleDirectImage_comp_underlying (etaleZariskiRingedToposMorphism U))
    ∀
      (_ : A.IsQuasicoherent) (_ : B.IsQuasicoherent)
      (A₁ B₁ : U.Modules)
    (bA : uliftModulePresheaf.{1} U.ringCatSheaf.obj A₁.val ≅ schemeEtaleZariskiModulePresheaf U A)
    (bB : uliftModulePresheaf.{1} U.ringCatSheaf.obj B₁.val ≅ schemeEtaleZariskiModulePresheaf U B)
      (δ : A ⟶ B)
      (_ : ∀ x, s₀ (d x) =
        δ.val.app (op (TopChart U)) (s x))
      (l : Y → Γ(A₁, ⊤)) (j : Y₀ → Γ(B₁, ⊤))
      (_ : ∀ x, cast (etaleZariskiDirectImage_obj_eq_top U A ⊤)
          (bA.hom.app (op ⊤) (ULift.up (l x))) =
          s x)
      (_ : ∀ x, cast (etaleZariskiDirectImage_obj_eq_top U B ⊤)
          (bB.hom.app (op ⊤) (ULift.up (j x))) =
          s₀ x)
      {T : DifferentialStackModules (schemeStack U)} (γ : A ⟶ T) (b : T ≅ M)
      (r : uliftModulePresheaf.{1} U.ringCatSheaf.obj J.val ≅ schemeEtaleZariskiModulePresheaf U T)
      (t : uliftModulePresheaf.{1} U.ringCatSheaf.obj J.val ≅ schemeEtaleZariskiModulePresheaf U M)
      (_ : isChartEtaleModuleComparison U J M t (F.map a.inv))
      (_ : ∀ z : Γ(J, ⊤), (G.map b.hom).val.app V (r.hom.app (op ⊤) (ULift.up z)) =
        t.hom.app (op ⊤) (ULift.up z))
      (v : B ⟶ N) (w : (γ ≫ b.hom) ≫ F.map f = δ ≫ v)
    (_ : IsIso (homologyMap (doubleMap (show (ComplexShape.up ℤ).Rel (-1) 0 by decide)
      (by decide) (γ ≫ b.hom) v w) 0))
    (_ : Epi (homologyMap (doubleMap (show (ComplexShape.up ℤ).Rel (-1) 0 by decide)
      (by decide) (γ ≫ b.hom) v w) (-1)))
      (_ : Epi γ) (q : Y → Γ(M₁, ⊤)),
      (∀ x, γ.val.app (op (TopChart U)) (s x) =
        (uD.hom.app T).hom.app V (r.hom.app (op ⊤) (ULift.up (a.hom.val.app (op ⊤) (q x))))) →
    ∃ v' : Γ(B₁, ⊤) →ₗ[Γ(U, ⊤)] Γ(N₁, ⊤), Function.Surjective v' ∧
      ∀ x, v' (j (d x)) = Scheme.Modules.Hom.app f ⊤ (q x) := by
  intro G V F M N uD ha hb A₁ B₁ bA bB δ hδ₀ l j el ej T γ b r t ht hbt v w h₀ h₁ hepi q hq
  dsimp only [uD,V] at hq
  obtain ⟨bM, hM⟩ := exists_chartEtaleModel U M₁ hm M (Iso.refl _)
  obtain ⟨δ', u', v', hδ, hu, hc, _, _, hv⟩ := regularSpecialization_nativeSections ha hb A₁ B₁ M₁ N₁ hm hn f
    w h₀ h₁ bA bB bM hM
  have hs := coneSpecialization_chartEpi ha (regularSpecialization_nativeQC U M₁ hm)
    (γ ≫ b.hom) A₁ M₁ bA bM u' hu
  refine ⟨v', ?_, ?_⟩
  · intro y
    obtain ⟨z,t',ht'⟩ := hv y
    obtain ⟨x,rfl⟩ := hs t'
    refine ⟨z - δ' x, ?_⟩
    rw [map_sub, hc, ht', sub_sub_cancel]
  · intro x
    have hrow := regularSpecialization_markedRows d s s₀ A₁ B₁
      (fun x => bA.hom.app (op ⊤) (ULift.up x)) (fun y => bB.hom.app (op ⊤) (ULift.up y))
      δ hδ₀ l j el ej δ' hδ x
    let xx := bA.hom.app (op ⊤) (ULift.up (l x))
    let zz := r.hom.app (op ⊤) (ULift.up (a.hom.val.app (op ⊤) (q x)))
    have hz := regularSpecialization_directValue U γ xx (s x) zz (el x) (hq x)
    have hcol := hu (l x) (q x)
      (regularSpecialization_frameValue a γ b r t bM ht hM hbt xx (q x) hz)
    exact (congrArg v' hrow.symm).trans ((hc _).trans (congrArg (Scheme.Modules.Hom.app f ⊤) hcol))

end HodgeAtoms.Stack
