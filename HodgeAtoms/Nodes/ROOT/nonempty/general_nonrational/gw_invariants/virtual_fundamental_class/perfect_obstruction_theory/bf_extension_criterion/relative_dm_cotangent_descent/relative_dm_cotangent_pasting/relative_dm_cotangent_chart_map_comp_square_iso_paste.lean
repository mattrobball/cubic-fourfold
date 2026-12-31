module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_total_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_square_source_map_comp
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_composition_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_descended_map_comp_public.ringedToposPastedPullbackComp
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_square_map_public.ringedToposDerivedPullbackSquareIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.derived_pullback_square_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.derived_pullback_paste_factorization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.derived_pullback_paste_projection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.iso_alpha_unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.iso_api

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquareLocalFactor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquareSourceAugmentationCell.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_presentation_map_comp.api

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_composition_inverse_image_compatibility.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_composition_iso.api

public section

namespace HodgeAtoms.Stack

open AlgebraicGeometry CategoryTheory Bicategory TauCeti.AlgebraicGeometry
open CategoryTheory.Sheaf
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace RelativeDmCotangentPresentationMap

local notation "EtaleRing" Z:max =>
  ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor Z))

local notation "StackIso" Z:max W:max p:max q:max =>
  @Iso (StackInGroupoids.toSchPseudofunctor Z ⟶ StackInGroupoids.toSchPseudofunctor W)
    (Bicategory.homCategory
      (StackInGroupoids.toSchPseudofunctor Z) (StackInGroupoids.toSchPseudofunctor W)) p q

local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)

variable {X S X' S' X'' S'' : StackInGroupoids.{u}}
variable (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X') (hX'' : IsDeligneMumford X'')
variable (hS : IsAlgebraicStack S) (hS' : IsAlgebraicStack S') (hS'' : IsAlgebraicStack S'')
variable {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
  {f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
  {f'' : X''.toSchPseudofunctor ⟶ S''.toSchPseudofunctor}
variable {A : RelativeDmCotangentPresentation f}
  {B : RelativeDmCotangentPresentation f'}
  {C : RelativeDmCotangentPresentation f''}
variable {g : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
  {h : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
  {g' : X''.toSchPseudofunctor ⟶ X'.toSchPseudofunctor}
  {h' : S''.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
variable {e : StackIso X' S (g.vcomp f) (f'.vcomp h)}
  {e' : StackIso X'' S' (g'.vcomp f') (f''.vcomp h')}
variable (P' : RelativeDmCotangentPresentationMap (X := X') (S := S') (X' := X'') (S' := S'')
    B C g' h' e')
variable (P : RelativeDmCotangentPresentationMap (X := X) (S := S) (X' := X') (S' := S')
    A B g h e)

set_option hygiene false in
set_option quotPrecheck false in
local notation "CechShA" =>
  SimplicialSpaceEtaleSite.structureSheaf
    (strictifyRepresentedDiagram
      (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u})
        (𝟙 X.toSchPseudofunctor) A.source.map)
      (fun n => (relativeCechAlgebraicSpaceModels hX.isAlgebraicStack (𝟙 X.toSchPseudofunctor)
        (stackIdentity_isRepresentable X) A.source n).1.1)
      (fun n => (relativeCechAlgebraicSpaceModels hX.isAlgebraicStack (𝟙 X.toSchPseudofunctor)
        (stackIdentity_isRepresentable X) A.source n).1.2))

set_option hygiene false in
set_option quotPrecheck false in
local notation "CechShB" =>
  SimplicialSpaceEtaleSite.structureSheaf
    (strictifyRepresentedDiagram
      (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u})
        (𝟙 X'.toSchPseudofunctor) B.source.map)
      (fun n => (relativeCechAlgebraicSpaceModels hX'.isAlgebraicStack (𝟙 X'.toSchPseudofunctor)
        (stackIdentity_isRepresentable X') B.source n).1.1)
      (fun n => (relativeCechAlgebraicSpaceModels hX'.isAlgebraicStack (𝟙 X'.toSchPseudofunctor)
        (stackIdentity_isRepresentable X') B.source n).1.2))

set_option hygiene false in
set_option quotPrecheck false in
local notation "CechShC" =>
  SimplicialSpaceEtaleSite.structureSheaf
    (strictifyRepresentedDiagram
      (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u})
        (𝟙 X''.toSchPseudofunctor) C.source.map)
      (fun n => (relativeCechAlgebraicSpaceModels hX''.isAlgebraicStack (𝟙 X''.toSchPseudofunctor)
        (stackIdentity_isRepresentable X'') C.source n).1.1)
      (fun n => (relativeCechAlgebraicSpaceModels hX''.isAlgebraicStack (𝟙 X''.toSchPseudofunctor)
        (stackIdentity_isRepresentable X'') C.source n).1.2))

variable [hCataX : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (EtaleRing X))]
variable [hCataX' : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (EtaleRing X'))]
variable [hCataX'' : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (EtaleRing X''))]
variable [hCataA : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf CechShA))]
variable [hCataB : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf CechShB))]
variable [hCataC : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf CechShC))]
variable [hAddF : ((structureSheafCommRing X.toSchPseudofunctor).modulePullback
    (structureSheafCommRing X'.toSchPseudofunctor)
    (inducedEtaleRingedToposMorphism g hX hX')).Additive]
variable [hDerF : Functor.HasLeftDerivedFunctor
    (((structureSheafCommRing X.toSchPseudofunctor).modulePullback
        (structureSheafCommRing X'.toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism g hX hX')).mapHomotopyCategory
      (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
    (HomotopyCategory.quasiIso (SheafOfModules.{u + 1} (EtaleRing X)) (ComplexShape.up ℤ))]
variable [hAddG : ((structureSheafCommRing X'.toSchPseudofunctor).modulePullback
    (structureSheafCommRing X''.toSchPseudofunctor)
    (inducedEtaleRingedToposMorphism g' hX' hX'')).Additive]
variable [hDerG : Functor.HasLeftDerivedFunctor
    (((structureSheafCommRing X'.toSchPseudofunctor).modulePullback
        (structureSheafCommRing X''.toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism g' hX' hX'')).mapHomotopyCategory
      (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
    (HomotopyCategory.quasiIso (SheafOfModules.{u + 1} (EtaleRing X')) (ComplexShape.up ℤ))]
variable [hAddGF : ((structureSheafCommRing X.toSchPseudofunctor).modulePullback
    (structureSheafCommRing X''.toSchPseudofunctor)
    (inducedEtaleRingedToposMorphism (g'.vcomp g) hX hX'')).Additive]
variable [hDerGF : Functor.HasLeftDerivedFunctor
    (((structureSheafCommRing X.toSchPseudofunctor).modulePullback
        (structureSheafCommRing X''.toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism (g'.vcomp g) hX hX'')).mapHomotopyCategory
      (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
    (HomotopyCategory.quasiIso (SheafOfModules.{u + 1} (EtaleRing X)) (ComplexShape.up ℤ))]
variable [hAddFG : ((structureSheafCommRing X.toSchPseudofunctor).modulePullback
    (structureSheafCommRing X''.toSchPseudofunctor)
    (Sheaf.RingedToposMorphism.comp (inducedEtaleRingedToposMorphism g hX hX')
      (inducedEtaleRingedToposMorphism g' hX' hX''))).Additive]
variable [hDerFG : Functor.HasLeftDerivedFunctor
    (((structureSheafCommRing X.toSchPseudofunctor).modulePullback
        (structureSheafCommRing X''.toSchPseudofunctor)
        (Sheaf.RingedToposMorphism.comp (inducedEtaleRingedToposMorphism g hX hX')
          (inducedEtaleRingedToposMorphism g' hX' hX''))).mapHomotopyCategory
      (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
    (HomotopyCategory.quasiIso (SheafOfModules.{u + 1} (EtaleRing X)) (ComplexShape.up ℤ))]

set_option hygiene false in
set_option quotPrecheck false in
local notation "epsA" =>
  relativeCotangentAugmentation hX.isAlgebraicStack (𝟙 X.toSchPseudofunctor)
    (stackIdentity_isRepresentable X) A.source hX

set_option hygiene false in
set_option quotPrecheck false in
local notation "epsB" =>
  relativeCotangentAugmentation hX'.isAlgebraicStack (𝟙 X'.toSchPseudofunctor)
    (stackIdentity_isRepresentable X') B.source hX'

set_option hygiene false in
set_option quotPrecheck false in
local notation "epsC" =>
  relativeCotangentAugmentation hX''.isAlgebraicStack (𝟙 X''.toSchPseudofunctor)
    (stackIdentity_isRepresentable X'') C.source hX''

set_option hygiene false in
set_option quotPrecheck false in
local notation "pCmp" =>
  relativeCechSquareSourceMap hX.isAlgebraicStack hX'.isAlgebraicStack
    (𝟙 X.toSchPseudofunctor) (𝟙 X'.toSchPseudofunctor)
    (stackIdentity_isRepresentable X) (stackIdentity_isRepresentable X') g g
    ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) g).trans
      (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) g).symm)
    A.source B.source P.sourceMap P.sourceComm

set_option hygiene false in
set_option quotPrecheck false in
local notation "p'Cmp" =>
  relativeCechSquareSourceMap hX'.isAlgebraicStack hX''.isAlgebraicStack
    (𝟙 X'.toSchPseudofunctor) (𝟙 X''.toSchPseudofunctor)
    (stackIdentity_isRepresentable X') (stackIdentity_isRepresentable X'') g' g'
    ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) g').trans
      (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) g').symm)
    B.source C.source P'.sourceMap P'.sourceComm

set_option hygiene false in
set_option quotPrecheck false in
local notation "pPaCmp" =>
  relativeCechSquareSourceMap hX.isAlgebraicStack hX''.isAlgebraicStack
    (𝟙 X.toSchPseudofunctor) (𝟙 X''.toSchPseudofunctor)
    (stackIdentity_isRepresentable X) (stackIdentity_isRepresentable X'')
    (g'.vcomp g) (g'.vcomp g)
    ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) (g'.vcomp g)).trans
      (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) (g'.vcomp g)).symm)
    A.source C.source (P'.comp P).sourceMap (P'.comp P).sourceComm

set_option hygiene false in
set_option quotPrecheck false in
local notation "eP" => (P.totalSquares hX hX' hS hS').2.choose_spec.choose_spec.choose

set_option hygiene false in
set_option quotPrecheck false in
local notation "eP'" => (P'.totalSquares hX' hX'' hS' hS'').2.choose_spec.choose_spec.choose

set_option hygiene false in
set_option quotPrecheck false in
local notation "ePa" =>
  ((P'.comp P).totalSquares hX hX'' hS hS'').2.choose_spec.choose_spec.choose

set_option hygiene false in
set_option quotPrecheck false in
local notation "sigmaP" => (sourceMap_comp hX hX' hX'' hS hS' hS'' P' P).2.2.1.choose

open Opposite SimplicialSpaceEtaleSite
universe w

theorem transposePaste {I J K : Type w} [SmallCategory I] [SmallCategory J]
    [SmallCategory K] {S : GrothendieckTopology I} {T : GrothendieckTopology J}
    {U : GrothendieckTopology K} (p : GeometricMorphism S T) (q : GeometricMorphism T U)
    (r : GeometricMorphism S U) (σ : GeometricMorphism.Iso r (p.comp q))
    {A : Sheaf S (Type w)} {B : Sheaf T (Type w)} {C : Sheaf U (Type w)}
    (a : p.L.obj A ⟶ B) (b : q.L.obj B ⟶ C) :
    r.adj.homEquiv _ _ (σ.alpha.hom.app A ≫ q.L.map a ≫ b) ≫ σ.beta.hom.app C =
      p.adj.homEquiv _ _ a ≫ p.R.map (q.adj.homEquiv _ _ b) := by
  have h : r.adj.unit.app A ≫ r.R.map (σ.alpha.hom.app A) ≫
      σ.beta.hom.app (q.L.obj (p.L.obj A)) = (p.adj.comp q.adj).unit.app A :=
    NatTrans.congr_app σ.unit_compat A
  have n : r.R.map (q.L.map a ≫ b) ≫ σ.beta.hom.app C =
      σ.beta.hom.app (q.L.obj (p.L.obj A)) ≫ p.R.map (q.R.map (q.L.map a ≫ b)) :=
    σ.beta.hom.naturality (q.L.map a ≫ b)
  refine Eq.trans (b := (p.adj.comp q.adj).homEquiv A C (q.L.map a ≫ b)) ?_ ?_
  · erw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, r.R.map_comp,
      Category.assoc, Category.assoc, n, ← h]
    erw [Functor.comp_map, Category.assoc, Category.assoc]
    rfl
  · rw [Adjunction.comp_homEquiv, Equiv.trans_apply, q.adj.homEquiv_naturality_left,
      p.adj.homEquiv_naturality_right]

theorem degreeCover_injective {D : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}}
    {n : SemiSimplexCategoryᵒᵖ} {Y Z : AlgebraicSpaceEtaleObject
      (ofAlgSpace (D.obj n)).toSchPseudofunctor} {W : SimplicialSpaceEtaleSite D}
    (f : Y ⟶ Z) (e : (degreeInclusion D n).obj Z ≅ W)
    (hc : Sieve.ofArrows (fun _ : Unit => Y) (fun _ => f) ∈
      etaleTopology (ofAlgSpace (D.obj n)).toSchPseudofunctor Z)
    (F : Sheaf (topology D) (Type (u + 1))) :
    Function.Injective (F.obj.map ((degreeInclusion D n).map f ≫ e.hom).op) := by
  intro x y h
  have h' : F.obj.map e.hom.op x = F.obj.map e.hom.op y := by
    apply (degreeInclusion_isSheaf D n F).isSeparated Z _ hc
    intro T k hk
    obtain ⟨_, a, _, ⟨⟨⟩⟩, rfl⟩ := hk
    change F.obj.map ((degreeInclusion D n).map (a ≫ f)).op (F.obj.map e.hom.op x) =
      F.obj.map ((degreeInclusion D n).map (a ≫ f)).op (F.obj.map e.hom.op y)
    simp only [Functor.map_comp, op_comp, ConcreteCategory.comp_apply] at h ⊢
    rw [h]
  have inv (t : F.obj.obj (op W)) : F.obj.map e.inv.op (F.obj.map e.hom.op t) = t := by
    change (F.obj.map e.hom.op ≫ F.obj.map e.inv.op) t = t
    rw [← Functor.map_comp, ← op_comp, e.inv_hom_id, op_id, F.obj.map_id]
    rfl
  exact (inv x).symm.trans ((congrArg (F.obj.map e.inv.op) h').trans (inv y))

set_option backward.isDefEq.respectTransparency false in
theorem factorCover
    {Y Z : StackInGroupoids.{u}} (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z)
    (g₀ : Z.toSchPseudofunctor ⟶ Y.toSchPseudofunctor) (a : SmoothAtlas Z.toSchPseudofunctor)
    (U : SimplicialSpaceEtaleSite (strictifyRepresentedDiagram
      (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u}) (𝟙 Z.toSchPseudofunctor) a.map)
      (fun n => (relativeCechAlgebraicSpaceModels hZ.isAlgebraicStack
        (𝟙 Z.toSchPseudofunctor) (stackIdentity_isRepresentable Z) a n).1.1)
      (fun n => (relativeCechAlgebraicSpaceModels hZ.isAlgebraicStack
        (𝟙 Z.toSchPseudofunctor) (stackIdentity_isRepresentable Z) a n).1.2)))
    (n : SemiSimplexCategoryᵒᵖ) (hn : U.obj.right = n)
    (V : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    (t : Σ φ : U.obj.left ⟶ V.V,
      relativeCechEtaleObjectAugmentation hZ.isAlgebraicStack (𝟙 Z.toSchPseudofunctor)
        (stackIdentity_isRepresentable Z) a U ≫ g₀ ≅ ofPresheafHom φ.hom ≫ V.v) :
    let D := strictifyRepresentedDiagram
      (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u}) (𝟙 Z.toSchPseudofunctor) a.map)
      (fun i => (relativeCechAlgebraicSpaceModels hZ.isAlgebraicStack
        (𝟙 Z.toSchPseudofunctor) (stackIdentity_isRepresentable Z) a i).1.1)
      (fun i => (relativeCechAlgebraicSpaceModels hZ.isAlgebraicStack
        (𝟙 Z.toSchPseudofunctor) (stackIdentity_isRepresentable Z) a i).1.2)
    ∃ (W : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj n)).toSchPseudofunctor)
      (r : (degreeInclusion D n).obj W ⟶ U)
      (V' : AlgebraicSpaceEtaleObject Z.toSchPseudofunctor)
      (k : relativeCechEtaleLift hZ.isAlgebraicStack (𝟙 Z.toSchPseudofunctor)
        (stackIdentity_isRepresentable Z) a ((degreeInclusion D n).obj W) V')
      (l : ((sectionPairFunctor g₀ hY hZ).obj V).obj.obj (op V')),
      (∀ F : Sheaf (topology D) (Type (u + 1)), Function.Injective (F.obj.map r.op)) ∧
      relativeCechEtaleLiftRestrict hZ.isAlgebraicStack (𝟙 Z.toSchPseudofunctor)
        (stackIdentity_isRepresentable Z) a r
        (whiskerRightIso (relativeCechEtaleAugmentationNaturality hZ.isAlgebraicStack
          (𝟙 Z.toSchPseudofunctor) (stackIdentity_isRepresentable Z) a r) g₀ ≪≫
          associator (ofPresheafHom r.hom.left.hom)
            (relativeCechEtaleObjectAugmentation hZ.isAlgebraicStack
              (𝟙 Z.toSchPseudofunctor) (stackIdentity_isRepresentable Z) a U) g₀) t =
      relativeCechSquareComposeLift hY hZ hZ.isAlgebraicStack (𝟙 Z.toSchPseudofunctor)
        (stackIdentity_isRepresentable Z) g₀ a ((degreeInclusion D n).obj W) V V' k l := by
  subst n
  obtain ⟨W, f₀, i, V', k, l, hc, hf⟩ :=
    relativeCechSquareTwistedLift_locally_factor hY hZ hZ.isAlgebraicStack
      (𝟙 Z.toSchPseudofunctor) (stackIdentity_isRepresentable Z) g₀ a U V t
  exact ⟨W, _, V', k, l, degreeCover_injective f₀ i hc, hf⟩

set_option backward.isDefEq.respectTransparency false in
theorem sourceBeta_apply {D E F : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}}
    (p : E ⟶ D) (q : F ⟶ E) (r : F ⟶ D) (hr : r = q ≫ p)
    (σ : RingedToposMorphism.Iso (Ringed r) ((Ringed p).comp (Ringed q)))
    (hs : σ.toGeometricIso.beta =
      eqToIso (congrArg (fun m => (Ringed m).geometric.R) hr) ≪≫
        (@Functor.sheafPushforwardContinuousComp' _ _ _ _ _ _ _ _ _
          (pullbackFunctorCompIso p q) (Type (u + 1)) _
          (topology _) (topology _) (topology _)
          (pullbackFunctor_isSiteMorphism p).1 (pullbackFunctor_isSiteMorphism q).1
          (pullbackFunctor_isSiteMorphism (q ≫ p)).1).symm)
    (V : Sheaf (topology F) (Type (u + 1))) (U : SimplicialSpaceEtaleSite D)
    (x : V.obj.obj (op (pullbackObj r U))) :
    (σ.toGeometricIso.beta.hom.app V).hom.app (op U) x =
      V.obj.map ((pullbackFunctorCompIso p q ≪≫
        eqToIso (congrArg pullbackFunctor hr.symm)).hom.app U).op x := by
  subst r
  rw [hs]
  simp only [eqToIso_refl, Iso.refl_trans, Iso.trans_refl, Iso.symm_hom]
  rfl

set_option quotPrecheck false in
local notation "sectionMap(" X ", " V ", " P ", " s ")" =>
  ((sheafificationAdjunction (etaleTopology (X).toSchPseudofunctor) (Type _)).homEquiv
    (yoneda.obj V) P).symm (yonedaEquiv.symm s)

set_option backward.isDefEq.respectTransparency false in
/-- Pasting coherence for the derived pullback comparison of the composite square:
for composable presentation maps `P` (from `A` to `B` over the square `(g, h, e)`) and
`P'` (from `B` to `C` over `(g', h', e')`), the derived pullback square isomorphism built
from the augmentation comparison chosen for the composite presentation map `P'.comp P`
by `totalSquares` satisfies the composition coherence of
`ringedToposCotangentDescendedMap_comp`: it is the whiskering of the total pullback
two-morphism comparison for `etaleRingedToposCompositionIso` and the composition comparison,
followed by the associator, the primed square isomorphism, the symmetrized associator, the
unprimed square isomorphism pulled back along the primed Čech source comparison, the
associator of the atlas pullbacks, and the pasted pullback comparison built from the
canonical source-map comparison `σP` of `relative_dm_cotangent_square_source_map_comp`:
the unique ringed-topos isomorphism whose geometric direct-image component `beta` is
transport along the equality of the composite source map with the composite of the two
source maps, followed by the inverse sheaf-pushforward comparison of
`pullbackFunctorCompIso` of the two source maps (a ringed-topos isomorphism is determined
by its beta component, so `σP` is pinned down, not an arbitrary witness). With `σP` so
pinned, the augmentation comparison of the composite pastes from those of `P` and `P'`. -/
@[blueprint "relative_dm_cotangent_chart_map_comp_square_iso_paste"]
theorem cotangentMap_comp_pasteSquareIso :
    ringedToposDerivedPullbackSquareIso epsA epsC
      (inducedEtaleRingedToposMorphism (g'.vcomp g) hX hX'')
      (Ringed pPaCmp) ePa =
    Functor.isoWhiskerRight
        (Sheaf.totalPullbackTwoMorphismComparison.{u + 1}
            (etaleRingedToposCompositionIso g g' hX hX' hX'') ≪≫
          Sheaf.totalPullbackCompositionComparison.{u + 1}
            (inducedEtaleRingedToposMorphism g hX hX')
            (inducedEtaleRingedToposMorphism g' hX' hX''))
        ((structureSheafCommRing X''.toSchPseudofunctor).ringedToposTotalLeftPullback
          CechShC epsC) ≪≫
      ((structureSheafCommRing X.toSchPseudofunctor).ringedToposTotalLeftPullback
          (structureSheafCommRing X'.toSchPseudofunctor)
          (inducedEtaleRingedToposMorphism g hX hX')).associator
        ((structureSheafCommRing X'.toSchPseudofunctor).ringedToposTotalLeftPullback
          (structureSheafCommRing X''.toSchPseudofunctor)
          (inducedEtaleRingedToposMorphism g' hX' hX''))
        ((structureSheafCommRing X''.toSchPseudofunctor).ringedToposTotalLeftPullback
          CechShC epsC) ≪≫
      ((structureSheafCommRing X.toSchPseudofunctor).ringedToposTotalLeftPullback
          (structureSheafCommRing X'.toSchPseudofunctor)
          (inducedEtaleRingedToposMorphism g hX hX')).isoWhiskerLeft
        (ringedToposDerivedPullbackSquareIso epsB epsC
          (inducedEtaleRingedToposMorphism g' hX' hX'')
          (Ringed p'Cmp) eP') ≪≫
      (((structureSheafCommRing X.toSchPseudofunctor).ringedToposTotalLeftPullback
              (structureSheafCommRing X'.toSchPseudofunctor)
              (inducedEtaleRingedToposMorphism g hX hX')).associator
          ((structureSheafCommRing X'.toSchPseudofunctor).ringedToposTotalLeftPullback
            CechShB epsB)
          (ringedToposTotalLeftPullback CechShB CechShC (Ringed p'Cmp))).symm ≪≫
      Functor.isoWhiskerRight
          (ringedToposDerivedPullbackSquareIso epsA epsB
            (inducedEtaleRingedToposMorphism g hX hX')
            (Ringed pCmp) eP)
          (ringedToposTotalLeftPullback CechShB CechShC (Ringed p'Cmp)) ≪≫
      ((structureSheafCommRing X.toSchPseudofunctor).ringedToposTotalLeftPullback
          CechShA epsA).associator
        (ringedToposTotalLeftPullback CechShA CechShB (Ringed pCmp))
        (ringedToposTotalLeftPullback CechShB CechShC (Ringed p'Cmp)) ≪≫
      ((structureSheafCommRing X.toSchPseudofunctor).ringedToposTotalLeftPullback
          CechShA epsA).isoWhiskerLeft
        (ringedToposPastedPullbackComp (Ringed pCmp) (Ringed p'Cmp) (Ringed pPaCmp) sigmaP) := by
  obtain ⟨c₁, hc₁, -⟩ := derivedPullbackPasteFactorization epsA
    (inducedEtaleRingedToposMorphism g hX hX') epsB (Ringed pCmp) (Ringed p'Cmp)
    (Ringed pPaCmp) eP sigmaP
  obtain ⟨c₂, hc₂, -⟩ := derivedPullbackPasteProjection
    (inducedEtaleRingedToposMorphism g hX hX') epsB epsC
    (inducedEtaleRingedToposMorphism g' hX' hX'')
    (inducedEtaleRingedToposMorphism (g'.vcomp g) hX hX'') (Ringed p'Cmp) eP'
    (etaleRingedToposCompositionIso g g' hX hX' hX'')
  set en' := c₁.trans c₂ with hen'_def
  have hspecPa : relativeCechSquareAugmentationOnRepresentables hX hX''
      hX.isAlgebraicStack hX''.isAlgebraicStack (𝟙 X.toSchPseudofunctor)
      (𝟙 X''.toSchPseudofunctor) (stackIdentity_isRepresentable X)
      (stackIdentity_isRepresentable X'') (g'.vcomp g) (g'.vcomp g)
      ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) (g'.vcomp g)).trans
        (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) (g'.vcomp g)).symm)
      A.source C.source (P'.comp P).sourceMap (P'.comp P).sourceComm
      ((P'.comp P).totalSquares hX hX'' hS hS'').2.choose_spec.choose ePa :=
    ((P'.comp P).totalSquares hX hX'' hS hS'').2.choose_spec.choose_spec.choose_spec
  have hspecP : relativeCechSquareAugmentationOnRepresentables hX hX'
      hX.isAlgebraicStack hX'.isAlgebraicStack (𝟙 X.toSchPseudofunctor)
      (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable X)
      (stackIdentity_isRepresentable X') g g
      ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) g).trans
        (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) g).symm)
      A.source B.source P.sourceMap P.sourceComm
      (P.totalSquares hX hX' hS hS').2.choose_spec.choose eP :=
    (P.totalSquares hX hX' hS hS').2.choose_spec.choose_spec.choose_spec
  have hspecP' : relativeCechSquareAugmentationOnRepresentables hX' hX''
      hX'.isAlgebraicStack hX''.isAlgebraicStack (𝟙 X'.toSchPseudofunctor)
      (𝟙 X''.toSchPseudofunctor) (stackIdentity_isRepresentable X')
      (stackIdentity_isRepresentable X'') g' g'
      ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) g').trans
        (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) g').symm)
      B.source C.source P'.sourceMap P'.sourceComm
      (P'.totalSquares hX' hX'' hS' hS'').2.choose_spec.choose eP' :=
    (P'.totalSquares hX' hX'' hS' hS'').2.choose_spec.choose_spec.choose_spec
  have hspec : relativeCechSquareAugmentationOnRepresentables hX hX''
      hX.isAlgebraicStack hX''.isAlgebraicStack (𝟙 X.toSchPseudofunctor)
      (𝟙 X''.toSchPseudofunctor) (stackIdentity_isRepresentable X)
      (stackIdentity_isRepresentable X'') (g'.vcomp g) (g'.vcomp g)
      ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) (g'.vcomp g)).trans
        (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) (g'.vcomp g)).symm)
      A.source C.source (P'.comp P).sourceMap (P'.comp P).sourceComm
      ((P'.comp P).totalSquares hX hX'' hS hS'').2.choose_spec.choose en' := by
    rw [relativeCechSquareAugmentationOnRepresentables_eq,
      relativeCechSquareAugmentationOnRepresentablesGeom_iff] at hspecP hspecP' ⊢
    have hPa := hspecPa
    rw [relativeCechSquareAugmentationOnRepresentables_eq,
      relativeCechSquareAugmentationOnRepresentablesGeom_iff] at hPa
    intro U W r V V' k k' l hl
    obtain ⟨W₁, r₁, Vmid, kmid, lmid, hcover, hfactor⟩ :=
      factorCover hX hX' g B.source (pullbackObj pCmp U) U.obj.right rfl V
        (relativeCechSquarePullbackLift hX.isAlgebraicStack hX'.isAlgebraicStack
          (𝟙 X.toSchPseudofunctor) (𝟙 X'.toSchPseudofunctor)
          (stackIdentity_isRepresentable X) (stackIdentity_isRepresentable X') g g
          ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) g).trans
            (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) g).symm)
          A.source B.source P.sourceMap P.sourceComm
          (P.totalSquares hX hX' hS hS').2.choose_spec.choose U V k)
    let U₁ := (SimplicialSpaceEtaleSite.degreeInclusion _ _).obj W₁
    obtain ⟨W₂, r₂, Vlast, klast, llast, hcover₂, hfactor₂⟩ :=
      factorCover hX' hX'' g' C.source (pullbackObj p'Cmp U₁) U₁.obj.right rfl Vmid
        (relativeCechSquarePullbackLift hX'.isAlgebraicStack hX''.isAlgebraicStack
          (𝟙 X'.toSchPseudofunctor) (𝟙 X''.toSchPseudofunctor)
          (stackIdentity_isRepresentable X') (stackIdentity_isRepresentable X'') g' g'
          ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) g').trans
            (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) g').symm)
          B.source C.source P'.sourceMap P'.sourceComm
          (P'.totalSquares hX' hX'' hS' hS'').2.choose_spec.choose U₁ Vmid kmid)
    let U₂ := (SimplicialSpaceEtaleSite.degreeInclusion _ _).obj W₂
    have hlocal₁ := hspecP U U₁ _ V Vmid k kmid lmid hfactor
    have hlocal₂ := hspecP' U₁ U₂ _ Vmid Vlast kmid klast llast hfactor₂
    have hp : pPaCmp = p'Cmp ≫ pCmp := (sourceMap_comp hX hX' hX'' hS hS' hS'' P' P).1
    have hσ := (sourceMap_comp hX hX' hX'' hS hS' hS'' P' P).2.2.1.choose_spec hp
    obtain ⟨⟨sc, hsc⟩, -⟩ := comp_atlasCells P' P
    let p := (Ringed pCmp).geometric
    let q := (Ringed p'Cmp).geometric
    let d := (Ringed pPaCmp).geometric
    let F := (inducedEtaleRingedToposMorphism g hX hX').geometric.L
    let G := (inducedEtaleRingedToposMorphism g' hX' hX'').geometric.L
    let H := (inducedEtaleRingedToposMorphism (g'.vcomp g) hX hX'').geometric.L
    let Q := (presheafToSheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).obj
      (yoneda.obj V)
    let Q₁ := (presheafToSheaf (etaleTopology X'.toSchPseudofunctor) (Type (u + 1))).obj
      (yoneda.obj Vmid)
    let a := sectionMap(X', Vmid, (sectionPairFunctor g hX hX').obj V, lmid) ≫
      sectionPairsToEtaleInverseImage hX hX' g V
    let b := sectionMap(X'', Vlast, (sectionPairFunctor g' hX' hX'').obj Vmid, llast) ≫
      sectionPairsToEtaleInverseImage hX' hX'' g' Vmid
    let pair := etaleCompositeSectionPair g g' hX hX' hX'' V Vmid Vlast lmid llast
    let c := sectionMap(X'', Vlast, (sectionPairFunctor (g'.vcomp g) hX hX'').obj V, pair) ≫
      sectionPairsToEtaleInverseImage hX hX'' (g'.vcomp g) V
    let α := (etaleRingedToposCompositionIso g g' hX hX' hX'').toGeometricIso.alpha
    have hab : b ≫ G.map a ≫ α.inv.app Q = c := by
      dsimp only [α]
      rw [etaleRingedToposCompositionIso_toGeometricIso_alpha]
      exact etaleCompositionGeometricInverseImageIso_inv_sections g g' hX hX' hX''
        V Vmid Vlast lmid llast
    let L := (epsC).geometric.L
    let M := (epsB).geometric.L
    let Y := L.obj (H.obj Q)
    let x := (relativeCechLiftIdentification hX.isAlgebraicStack (𝟙 X.toSchPseudofunctor)
      (stackIdentity_isRepresentable X) A.source hX V).inv.app (op U) k
    let y := (relativeCechLiftIdentification hX'.isAlgebraicStack (𝟙 X'.toSchPseudofunctor)
      (stackIdentity_isRepresentable X') B.source hX' Vmid).inv.app (op U₁) kmid
    let z := (relativeCechLiftIdentification hX''.isAlgebraicStack (𝟙 X''.toSchPseudofunctor)
      (stackIdentity_isRepresentable X'') C.source hX'' Vlast).inv.app (op U₂) klast
    let i := pullbackFunctorCompIso pCmp p'Cmp ≪≫ eqToIso (congrArg pullbackFunctor hp.symm)
    let j : U₂ ⟶ pullbackObj pPaCmp U := r₂ ≫ (pullbackFunctor p'Cmp).map r₁ ≫ i.hom.app U
    have hcomp := relativeCechSquarePullbackLift_paste hX hX' hX'' A.source B.source
      C.source g g' P.sourceComm P'.sourceComm (P'.comp P).sourceComm sc hsc
      (P.totalSquares hX hX' hS hS').2.choose_spec.choose
      (P'.totalSquares hX' hX'' hS' hS'').2.choose_spec.choose
      ((P'.comp P).totalSquares hX hX'' hS hS'').2.choose_spec.choose
      U W₁ W₂ V Vmid Vlast r₁ r₂ j (relativeCechPasteProjection pCmp p'Cmp pPaCmp hp r₁ r₂)
      k kmid klast lmid llast hfactor hfactor₂
    let m := p.adj.homEquiv ((epsA).geometric.L.obj Q) (M.obj (F.obj Q))
      ((eP).toGeometricIso.alpha.hom.app Q)
    let n := q.adj.homEquiv (M.obj Q₁) (L.obj (G.obj Q₁)) ((eP').toGeometricIso.alpha.hom.app Q₁)
    let t := (eP').toGeometricIso.alpha.hom.app (F.obj Q) ≫ L.map (α.inv.app Q)
    let v := q.adj.homEquiv (M.obj (F.obj Q)) Y t
    let u₀ := d.adj.homEquiv ((epsA).geometric.L.obj Q) Y (en'.toGeometricIso.alpha.hom.app Q)
    let u₁ := d.adj.homEquiv ((epsA).geometric.L.obj Q) Y ((ePa).toGeometricIso.alpha.hom.app Q)
    have hm : u₀ ≫ (sigmaP).toGeometricIso.beta.hom.app Y = m ≫ p.R.map v := by
      have hu : en'.toGeometricIso.alpha.hom.app Q =
          (sigmaP).toGeometricIso.alpha.hom.app ((epsA).geometric.L.obj Q) ≫
            q.L.map ((eP).toGeometricIso.alpha.hom.app Q) ≫ t := by
        rw [hen'_def, RingedToposMorphism.Iso.trans_alpha, hc₁, hc₂]
        simp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom,
          Functor.isoWhiskerRight_hom, Functor.whiskerLeft_app, Functor.whiskerRight_app,
          Iso.symm_hom, Functor.associator_hom_app, Functor.associator_inv_app,
          Category.assoc]
        erw [Category.id_comp, Category.id_comp, Category.id_comp]
      dsimp only [u₀]
      rw [hu]
      exact transposePaste p q d (sigmaP).toGeometricIso ((eP).toGeometricIso.alpha.hom.app Q) t
    let w := G.map a ≫ α.inv.app Q
    have hv : M.map a ≫ v = n ≫ q.R.map (L.map w) := by
      have hn : q.L.map (M.map a) ≫ (eP').toGeometricIso.alpha.hom.app (F.obj Q) =
          (eP').toGeometricIso.alpha.hom.app Q₁ ≫ L.map (G.map a) :=
        (eP').toGeometricIso.alpha.hom.naturality a
      dsimp only [v, t, n, w]
      rw [← q.adj.homEquiv_naturality_left, ← Category.assoc, hn, Category.assoc,
        ← L.map_comp, q.adj.homEquiv_naturality_right]
      rfl
    have H₁ : (M.obj (F.obj Q)).obj.map r₁.op (m.hom.app (op U) x) =
        (M.map a).hom.app (op U₁) y := hlocal₁
    have H₂ : (L.obj (G.obj Q₁)).obj.map r₂.op (n.hom.app (op U₁) y) =
        (L.map b).hom.app (op U₂) z := hlocal₂
    have H₃ : Y.obj.map j.op (u₁.hom.app (op U) x) = (L.map c).hom.app (op U₂) z :=
      hPa U U₂ j V Vlast k klast pair hcomp
    have H₀ : Y.obj.map j.op (u₀.hom.app (op U) x) = (L.map c).hom.app (op U₂) z := by
      have h0 : Y.obj.map (i.hom.app U).op (u₀.hom.app (op U) x) =
          v.hom.app (op (pullbackObj pCmp U)) (m.hom.app (op U) x) :=
        (sourceBeta_apply pCmp p'Cmp pPaCmp hp sigmaP hσ Y U _).symm.trans
          (congrArg (fun φ => φ.hom.app (op U) x) hm)
      have h1 : (q.R.obj Y).obj.map r₁.op
            (v.hom.app (op (pullbackObj pCmp U)) (m.hom.app (op U) x)) =
          (L.map w).hom.app (op (pullbackObj p'Cmp U₁)) (n.hom.app (op U₁) y) := by
        rw [← v.hom.naturality_apply, H₁]
        exact congrArg (fun φ => φ.hom.app (op U₁) y) hv
      have hw : L.map b ≫ L.map w = L.map c := (L.map_comp b w).symm.trans (congrArg L.map hab)
      have h2 : Y.obj.map r₂.op
          ((L.map w).hom.app (op (pullbackObj p'Cmp U₁)) (n.hom.app (op U₁) y)) =
          (L.map c).hom.app (op U₂) z := by
        rw [← (L.map w).hom.naturality_apply, H₂]
        exact congrArg (fun φ => φ.hom.app (op U₂) z) hw
      simp only [j, op_comp, Functor.map_comp, ConcreteCategory.comp_apply]
      exact (congrArg (Y.obj.map r₂.op) ((congrArg ((q.R.obj Y).obj.map r₁.op) h0).trans h1)).trans h2
    have he : u₀.hom.app (op U) x = u₁.hom.app (op U) x := by
      apply (Y.obj.mapIso (i.app U).op).toEquiv.injective
      apply hcover (q.R.obj Y)
      apply hcover₂ Y
      have hboth := H₀.trans H₃.symm
      simp only [j, op_comp, Functor.map_comp, ConcreteCategory.comp_apply] at hboth
      exact hboth
    exact (congrArg (Y.obj.map r.op) he).trans (hPa U W r V V' k k' l hl)
  have heq : en' = ePa :=
    relativeCechSquareAugmentationOnRepresentables_unique hX hX''
      hX.isAlgebraicStack hX''.isAlgebraicStack (𝟙 X.toSchPseudofunctor)
      (𝟙 X''.toSchPseudofunctor) (stackIdentity_isRepresentable X)
      (stackIdentity_isRepresentable X'') (g'.vcomp g) (g'.vcomp g)
      ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) (g'.vcomp g)).trans
        (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) (g'.vcomp g)).symm)
      A.source C.source (P'.comp P).sourceMap (P'.comp P).sourceComm
      ((P'.comp P).totalSquares hX hX'' hS hS'').2.choose_spec.choose hspec hspecPa
  apply derivedPullbackSquarePaste epsA (inducedEtaleRingedToposMorphism g hX hX') epsB
    (Ringed pCmp) (Ringed p'Cmp) (Ringed pPaCmp) epsC
    (inducedEtaleRingedToposMorphism g' hX' hX'')
    (inducedEtaleRingedToposMorphism (g'.vcomp g) hX hX'') eP eP' sigmaP
    (etaleRingedToposCompositionIso g g' hX hX' hX'') ePa
  rw [← heq, hen'_def, RingedToposMorphism.Iso.trans_alpha, hc₁, hc₂]
  aesop_cat

end RelativeDmCotangentPresentationMap
end HodgeAtoms.Stack
