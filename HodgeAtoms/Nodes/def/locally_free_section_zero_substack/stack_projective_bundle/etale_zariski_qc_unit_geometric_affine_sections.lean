module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.etale_zariski_ringed_topos_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1_pullback_triangles
import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_projective_bundle.etale_zariski_qc_unit_geometric_presheaf_separated_gluing
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.BoundedSiteSectionPullbackTransfer

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Sheaf
open HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.SchemeEtaleZariski

universe u v w

/-- Generic covering reduction: a presheaf of sets which separates at every object
and glues at `X` has bijective sheafification map at `X`. -/
private theorem toSheafifyBijectiveAtOfSeparatedGlue
    {C : Type v} [Category.{w, v} C] {J : GrothendieckTopology C}
    [HasWeakSheafify J (Type w)] [J.WEqualsLocallyBijective (Type w)]
    (Q : Cᵒᵖ ⥤ Type w) (X : C)
    (hsep : ∀ (W : C) (S : Sieve W), S ∈ J W → ∀ x y : Q.obj (Opposite.op W),
      (∀ (W' : C) (g : W' ⟶ W), S g → Q.map g.op x = Q.map g.op y) → x = y)
    (hglue : ∀ (S : Sieve X), S ∈ J X →
      ∀ (fam : ∀ (W' : C) (g : W' ⟶ X), S g → Q.obj (Opposite.op W')),
      (∀ (W₁ W₂ Z : C) (g₁ : W₁ ⟶ X) (g₂ : W₂ ⟶ X) (h₁ : S g₁) (h₂ : S g₂)
        (k₁ : Z ⟶ W₁) (k₂ : Z ⟶ W₂), k₁ ≫ g₁ = k₂ ≫ g₂ →
        Q.map k₁.op (fam W₁ g₁ h₁) = Q.map k₂.op (fam W₂ g₂ h₂)) →
      ∃ x : Q.obj (Opposite.op X), ∀ (W' : C) (g : W' ⟶ X) (hg : S g),
        Q.map g.op x = fam W' g hg) :
    Function.Bijective ((CategoryTheory.toSheafify J Q).app (Opposite.op X)) := by
  classical
  let η : Q ⟶ CategoryTheory.sheafify J Q := CategoryTheory.toSheafify J Q
  have hQ : Presieve.IsSheaf J (CategoryTheory.sheafify J Q) :=
    (CategoryTheory.isSheaf_iff_isSheaf_of_type J _).1
      ((CategoryTheory.presheafToSheaf J (Type w)).obj Q).property
  have hinj : ∀ (W : C), Function.Injective (η.app (Opposite.op W)) := by
    intro W x y hxy
    have hS := (inferInstance : Presheaf.IsLocallyInjective J η).equalizerSieve_mem x y hxy
    exact hsep W _ hS x y fun W' g hg => hg
  refine ⟨hinj X, fun q => ?_⟩
  have hS := (inferInstance : Presheaf.IsLocallySurjective J η).imageSieve_mem q
  let fam : ∀ (W' : C) (g : W' ⟶ X), (Presheaf.imageSieve η q) g → Q.obj (Opposite.op W') :=
    fun _ _ hg => hg.choose
  have hfam_spec : ∀ (W' : C) (g : W' ⟶ X) (hg : (Presheaf.imageSieve η q) g),
      η.app (Opposite.op W') (fam W' g hg) =
        (CategoryTheory.sheafify J Q).map g.op q := fun _ _ hg => hg.choose_spec
  have hcompat : ∀ (W₁ W₂ Z : C) (g₁ : W₁ ⟶ X) (g₂ : W₂ ⟶ X)
      (h₁ : (Presheaf.imageSieve η q) g₁) (h₂ : (Presheaf.imageSieve η q) g₂)
      (k₁ : Z ⟶ W₁) (k₂ : Z ⟶ W₂), k₁ ≫ g₁ = k₂ ≫ g₂ →
      Q.map k₁.op (fam W₁ g₁ h₁) = Q.map k₂.op (fam W₂ g₂ h₂) := by
    intro W₁ W₂ Z g₁ g₂ h₁ h₂ k₁ k₂ hk
    apply hinj Z
    have hn₁ := NatTrans.naturality_apply η k₁.op (fam W₁ g₁ h₁)
    have hn₂ := NatTrans.naturality_apply η k₂.op (fam W₂ g₂ h₂)
    rw [hn₁, hn₂, hfam_spec W₁ g₁ h₁, hfam_spec W₂ g₂ h₂]
    change ((CategoryTheory.sheafify J Q).map g₁.op ≫ (CategoryTheory.sheafify J Q).map k₁.op) q =
      ((CategoryTheory.sheafify J Q).map g₂.op ≫ (CategoryTheory.sheafify J Q).map k₂.op) q
    rw [← (CategoryTheory.sheafify J Q).map_comp, ← (CategoryTheory.sheafify J Q).map_comp,
      ← CategoryTheory.op_comp, ← CategoryTheory.op_comp, hk]
  obtain ⟨x, hx⟩ := hglue _ hS fam hcompat
  refine ⟨x, ?_⟩
  refine (hQ _ hS).isSeparatedFor.ext fun Y f hf => ?_
  rw [← NatTrans.naturality_apply η f.op x, hx Y f hf]
  exact hf.choose_spec


set_option backward.isDefEq.respectTransparency false in
/-- Over an affine open, the sections of the geometric (inverse-image/direct-image)
unit at a quasi-coherent module for `etaleZariskiRingedToposMorphism` are bijective:
sheafifying the presheaf pullback along the open-inclusion functor does not change
sections over the corresponding affine étale object. -/
@[blueprint "etale_zariski_qc_unit_geometric_affine_sections"]
theorem etaleZariskiQcUnitGeometricAffineSections (P : Scheme.{u}) (U : P.Opens)
    (hU : IsAffine U.toScheme)
    (M : SheafOfModules.{u + 1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} P).1))
    (hM : SheafOfModules.isQuasicoherent (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} P).1) M) :
    Function.Bijective
      (((Sheaf.moduleInverseImageDirectImageAdjunction
        (etaleZariskiRingedToposMorphism P)).unit.app M).val.app
        (Opposite.op (AsSmall.equiv.functor.obj U))) := by
  classical
  let Y := (schemeStack P).toSchPseudofunctor
  let chart := ((schemeEtaleComparisonFunctor P).obj (Scheme.Etale.mk (𝟙 P))).object
  let G := zariskiRestrictionSiteFunctor Y P chart.v chart.isEtale
  let e : P.Opens ≌ AsSmall.{u + 1} P.Opens := AsSmall.equiv
  let J₀ := Opens.grothendieckTopology P
  let J := e.inverse.inducedTopology J₀
  let K := etaleTopology Y
  let F := e.inverse ⋙ G
  letI : G.IsContinuous J₀ K :=
    openRestriction_isContinuous Y P G
      (NatIso.ofComponents (fun _ => Iso.refl _) (by intros; rfl))
  letI : F.IsContinuous J K := Functor.isContinuous_comp e.inverse G J J₀ K
  letI : RepresentablyFlat F := etaleZariskiOpenInclusion_flat P
  let X : Sheaf J (Type (u + 1)) :=
    (SheafOfModules.toSheaf (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} P).1) ⋙
      sheafCompose J (forget AddCommGrpCat.{u + 1})).obj M
  let Q : (AlgebraicSpaceEtaleObject Y)ᵒᵖ ⥤ Type (u + 1) := F.op.leftKanExtension X.obj
  have hgeom : (etaleZariskiRingedToposMorphism P).geometric =
      { L := F.sheafPullback (Type (u + 1)) J K
        R := F.sheafPushforwardContinuous _ J K
        adj := F.sheafAdjunctionContinuous _ J K
        preservesFiniteLimits :=
          Functor.sheafPullbackConstruction.preservesFiniteLimits F _ J K } := rfl
  have hW : K.WEqualsLocallyBijective (Type (u + 1)) := inferInstance
  have hB := etaleZariskiQcUnitGeometricPresheafSeparatedGluing P U M
  obtain ⟨hsep, hglue, hunit⟩ := hB
  have hSheafBij : Function.Bijective
      ((CategoryTheory.toSheafify K Q).app (Opposite.op (F.obj (e.functor.obj U)))) :=
    toSheafifyBijectiveAtOfSeparatedGlue Q (F.obj (e.functor.obj U)) hsep hglue
  have h1 : ∀ x : M.val.obj (Opposite.op (e.functor.obj U)),
      (((Sheaf.moduleInverseImageDirectImageAdjunction
          (etaleZariskiRingedToposMorphism P)).unit.app M).val.app
        (Opposite.op (e.functor.obj U))) x =
      ((etaleZariskiRingedToposMorphism P).geometric.adj.unit.app X).hom.app
        (Opposite.op (e.functor.obj U)) x := fun x => rfl
  let R := F.sheafPushforwardContinuous (Type (u + 1)) J K
  let L1 := F.sheafPullback (Type (u + 1)) J K
  let L2 := Functor.sheafPullbackConstruction.sheafPullback F (Type (u + 1)) J K
  let hadj1 : L1 ⊣ R := F.sheafAdjunctionContinuous (Type (u + 1)) J K
  let hadj2 : L2 ⊣ R :=
    Functor.sheafPullbackConstruction.sheafAdjunctionContinuous F (Type (u + 1)) J K
  let eIso := Functor.sheafPullbackConstruction.sheafPullbackIso F (Type (u + 1)) J K
  have hunitEq := Adjunction.unit_leftAdjointUniq_hom hadj1 hadj2
  have hcomp : ∀ x : M.val.obj (Opposite.op (e.functor.obj U)),
      ((R.map (eIso.hom.app X)).hom.app (Opposite.op (e.functor.obj U)))
          ((((Sheaf.moduleInverseImageDirectImageAdjunction
              (etaleZariskiRingedToposMorphism P)).unit.app M).val.app
            (Opposite.op (e.functor.obj U))) x) =
        ((CategoryTheory.toSheafify K Q).app (Opposite.op (F.obj (e.functor.obj U))))
          (((F.op.leftKanExtensionUnit X.obj).app (Opposite.op (e.functor.obj U))) x) := by
    intro x
    rw [h1 x]
    have hfx := ConcreteCategory.congr_hom
      (NatTrans.congr_app
        (congrArg InducedCategory.Hom.hom (NatTrans.congr_app hunitEq X))
        (Opposite.op (e.functor.obj U))) x
    simp only [NatTrans.comp_app, Functor.whiskerRight_app] at hfx
    have hf2 := ConcreteCategory.congr_hom
      (NatTrans.congr_app
        (Stacks.Sites.sheafPullbackConstruction_unit_app_hom F J K X)
        (Opposite.op (e.functor.obj U))) x
    simp only [NatTrans.comp_app, Functor.whiskerLeft_app] at hf2
    exact hfx.trans hf2
  have hRbij : Function.Bijective
      ((R.map (eIso.hom.app X)).hom.app (Opposite.op (e.functor.obj U))) := by
    have hiso : IsIso ((R.map (eIso.hom.app X)).hom.app (Opposite.op (e.functor.obj U))) :=
      inferInstance
    exact (CategoryTheory.isIso_iff_bijective _).mp hiso
  have hfun : (⇑((R.map (eIso.hom.app X)).hom.app (Opposite.op (e.functor.obj U))) ∘
        ⇑(((Sheaf.moduleInverseImageDirectImageAdjunction
            (etaleZariskiRingedToposMorphism P)).unit.app M).val.app
          (Opposite.op (e.functor.obj U)))) =
      (⇑((CategoryTheory.toSheafify K Q).app (Opposite.op (F.obj (e.functor.obj U)))) ∘
        ⇑((F.op.leftKanExtensionUnit X.obj).app (Opposite.op (e.functor.obj U)))) :=
    funext fun x => hcomp x
  have hcompBij : Function.Bijective
      (⇑((R.map (eIso.hom.app X)).hom.app (Opposite.op (e.functor.obj U))) ∘
        ⇑(((Sheaf.moduleInverseImageDirectImageAdjunction
            (etaleZariskiRingedToposMorphism P)).unit.app M).val.app
          (Opposite.op (e.functor.obj U)))) := by
    rw [hfun]
    exact hSheafBij.comp hunit
  refine ⟨fun a b hab => hcompBij.injective
    (congrArg (fun z => ((R.map (eIso.hom.app X)).hom.app (Opposite.op (e.functor.obj U))) z)
      hab), fun y => ?_⟩
  obtain ⟨x, hx⟩ := hcompBij.surjective
    ((R.map (eIso.hom.app X)).hom.app (Opposite.op (e.functor.obj U)) y)
  exact ⟨x, hRbij.injective hx⟩

end HodgeAtoms.SchemeEtaleZariski
