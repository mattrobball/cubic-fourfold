module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_relative_differential_on_sections
import HodgeAtoms.Nodes.Concepts.dm_relative_differential_on_sections.api
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.comp_assoc.api
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.comp_assoc.beta
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image.api.map_app
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_ring_map_toSheafify_app
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.sectionwise_value.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.geometric_morphism.api
import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_simplicial_map
import StacksFrontier.Cotangent.SheavesOfRings.InverseImageDerivations

public noncomputable section

open CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open Stacks.Sheaves.RingedToposModules (derivationSheafHom)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u w

set_option backward.isDefEq.respectTransparency false

/-- The transpose of a structure map, as a map of sheaves of sets into the direct image. -/
private def structureTranspose {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D} (g : GeometricMorphism J K)
    {A : Sheaf J CommRingCat.{w}} {A' : Sheaf K CommRingCat.{w}}
    (s : (Sheaf.ringedInverseImage g).obj A ⟶ A') :
    (sheafCompose J (forget CommRingCat.{w})).obj A ⟶
      g.R.obj ((sheafCompose K (forget CommRingCat.{w})).obj A') :=
  (sheafCompose J (forget CommRingCat.{w})).map
    ((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction g).homEquiv _ _ s)

/-- The section equation for a map into a direct image is one equation of morphisms of
sheaves of sets. -/
private theorem sectionEquation_iff {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D} (g : GeometricMorphism J K)
    {A : Sheaf J CommRingCat.{w}} {A' : Sheaf K CommRingCat.{w}}
    (s : (Sheaf.ringedInverseImage g).obj A ⟶ A') {S : Sheaf J (Type w)} {S' : Sheaf K (Type w)}
    (δ : (sheafCompose J (forget CommRingCat.{w})).obj A ⟶ S)
    (δ' : (sheafCompose K (forget CommRingCat.{w})).obj A' ⟶ S')
    (τ : S ⟶ g.R.obj S') :
    (∀ (V : C) (U : D)
        (a : (g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op U))
        (b : A.obj.obj (op V)),
      evaluateDirectImageSection (F := S') g a (τ.hom.app (op V) (δ.hom.app (op V) b)) =
        δ'.hom.app (op U) (cotangentPulledBackRingSections g s a b)) ↔
      δ ≫ τ = structureTranspose g s ≫ g.R.map δ' := by
  have key : ∀ (V : C) (U : D)
      (a : (g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op U))
      (b : A.obj.obj (op V)),
      evaluateDirectImageSection (F := S') g a ((g.R.map δ').hom.app (op V)
        ((structureTranspose g s).hom.app (op V) b)) =
        δ'.hom.app (op U) (cotangentPulledBackRingSections g s a b) := by
    intro V U a b
    refine (evaluateDirectImageSection_map g δ' a _).trans ?_
    exact congrArg (fun z => δ'.hom.app (op U) z) (evaluateDirectImageSection_ring g s a b)
  constructor
  · intro h
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext V
    ext b
    refine evaluateDirectImageSection_ext g fun U a => ?_
    exact (h V.unop U a b).trans (key V.unop U a b).symm
  · intro h V U a b
    refine Eq.trans ?_ (key V U a b)
    have h' := congrArg (fun m : (sheafCompose J (forget CommRingCat.{w})).obj A ⟶ g.R.obj S' =>
      m.hom.app (op V) b) h
    exact congrArg (evaluateDirectImageSection (F := S') g a) h'

/-- Section equations compose along a comparison of direct images. -/
private theorem sectionEquation_comp {C D E : Type*} [Category* C] [Category* D] [Category* E]
    {G : D ⥤ C} {F : E ⥤ D} {H : E ⥤ C} (β : H ⟶ F ⋙ G)
    {A₂ S₂ : C} {A₁ S₁ : D} {A₀ S₀ : E} [Mono (β.app S₀)]
    {δ₂ : A₂ ⟶ S₂} {δ₁ : A₁ ⟶ S₁} {δ₀ : A₀ ⟶ S₀}
    {βg : A₂ ⟶ G.obj A₁} {βf : A₁ ⟶ F.obj A₀} {βh : A₂ ⟶ H.obj A₀}
    {τg : S₂ ⟶ G.obj S₁} {τf : S₁ ⟶ F.obj S₀} {τh : S₂ ⟶ H.obj S₀}
    (hg : δ₂ ≫ τg = βg ≫ G.map δ₁) (hf : δ₁ ≫ τf = βf ≫ F.map δ₀)
    (hc : βh ≫ β.app A₀ = βg ≫ G.map βf) (hm : τh ≫ β.app S₀ = τg ≫ G.map τf) :
    δ₂ ≫ τh = βh ≫ H.map δ₀ := by
  rw [← cancel_mono (β.app S₀), Category.assoc, Category.assoc, hm, β.naturality δ₀,
    reassoc_of% hc, reassoc_of% hg, Functor.comp_map, ← G.map_comp, ← G.map_comp, hf]

/-- The transpose of a composite of maps out of left adjoints, through a composition
isomorphism of the left adjoints. -/
private theorem homEquiv_comp_mate {A B C : Type*} [Category* A] [Category* B] [Category* C]
    {Lg : A ⥤ B} {Rg : B ⥤ A} {Lf : B ⥤ C} {Rf : C ⥤ B} {Lh : A ⥤ C} {Rh : C ⥤ A}
    (adjg : Lg ⊣ Rg) (adjf : Lf ⊣ Rf) (adjh : Lh ⊣ Rh) (θ : Lg ⋙ Lf ≅ Lh)
    {M : A} {M' : B} {N : C} (dg : Lg.obj M ⟶ M') (df : Lf.obj M' ⟶ N) :
    adjh.homEquiv M N (θ.inv.app M ≫ Lf.map dg ≫ df) ≫
        (conjugateIsoEquiv adjh (adjg.comp adjf) θ).hom.app N =
      adjg.homEquiv M M' dg ≫ Rg.map (adjf.homEquiv M' N df) := by
  have h : ∀ k : Lh.obj M ⟶ N, (adjg.comp adjf).homEquiv M N (θ.hom.app M ≫ k) =
      adjh.homEquiv M N k ≫ (conjugateEquiv adjh (adjg.comp adjf) θ.hom).app N := by
    intro k
    rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, Category.assoc,
      (conjugateEquiv adjh (adjg.comp adjf) θ.hom).naturality k, ← Category.assoc (adjh.unit.app M),
      unit_conjugateEquiv adjh (adjg.comp adjf) θ.hom M, Functor.map_comp, Category.assoc]
  rw [conjugateIsoEquiv_apply_hom, ← h, Iso.hom_inv_id_app_assoc, Adjunction.comp_homEquiv]
  change adjg.homEquiv _ _ (adjf.homEquiv _ _ (Lf.map dg ≫ df)) = _
  rw [adjf.homEquiv_naturality_left, adjg.homEquiv_naturality_right]

/-- Morphisms of sheaves of sets out of a sheafified presheaf of rings are determined on the
image of the sheafification unit. -/
private theorem sheafRing_hom_ext {C : Type (u + 1)} [SmallCategory C]
    {J : GrothendieckTopology C} (P : Cᵒᵖ ⥤ CommRingCat.{u + 1}) {G : Sheaf J (Type (u + 1))}
    (m n : (sheafCompose J (forget CommRingCat.{u + 1})).obj
      ((presheafToSheaf J CommRingCat.{u + 1}).obj P) ⟶ G)
    (h : ∀ (V : Cᵒᵖ) (s : P.obj V), m.hom.app V ((toSheafify J P).app V s) =
      n.hom.app V ((toSheafify J P).app V s)) : m = n := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext V
  ext b
  have hS : Presheaf.imageSieve (toSheafify J P) b ∈ J V.unop :=
    Presheaf.imageSieve_mem J (toSheafify J P) b
  refine (((isSheaf_iff_isSheaf_of_type J _).1 G.property) _ hS).isSeparatedFor.ext
    fun W i hi => ?_
  obtain ⟨y, hy⟩ := hi
  refine (NatTrans.naturality_apply m.hom i.op b).symm.trans
    (Eq.trans ?_ (NatTrans.naturality_apply n.hom i.op b))
  change m.hom.app (op W) (((presheafToSheaf J CommRingCat.{u + 1}).obj P).obj.map i.op b) =
    n.hom.app (op W) (((presheafToSheaf J CommRingCat.{u + 1}).obj P).obj.map i.op b)
  erw [← hy]
  exact h (op W) y

/-- The transposed structure map of the induced étale morphism sends the sheafification of a
global function to its values at section pairs. -/
private theorem structureTranspose_toSheafify {X Y : StackInGroupoids.{u}}
    (k : StackInGroupoids.Hom Y X) (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) (s : globalFunctions V.V.obj) :
    (structureTranspose (inducedEtaleRingedToposMorphism k hX hY).geometric
        (inducedEtaleRingedToposMorphism k hX hY).structureMap).hom.app (op V)
        ((toSheafify (etaleTopology X.toSchPseudofunctor)
          (structurePresheaf X.toSchPseudofunctor)).app (op V) s) =
      sectionwiseValue k hX hY V s := by
  have hβ : (Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction
        (inducedEtaleRingedToposMorphism k hX hY).geometric).homEquiv _ _
        (inducedEtaleRingedToposMorphism k hX hY).structureMap =
      structureSheafRingMap k hX hY :=
    Equiv.apply_symm_apply _ _
  have h := structureSheafRingMap_toSheafify_app k hX hY V s
  rw [← hβ] at h
  exact h

/-- The structure-sheaf ring maps are compatible with composition of morphisms of
Deligne–Mumford stacks. -/
private theorem structureTranspose_composition_compat {X Y Z : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom Y X) (f : StackInGroupoids.Hom Z Y)
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z) :
    structureTranspose (inducedEtaleRingedToposMorphism (f.vcomp g) hX hZ).geometric
        (inducedEtaleRingedToposMorphism (f.vcomp g) hX hZ).structureMap ≫
      (etaleRingedToposCompositionIso g f hX hY hZ).toGeometricIso.beta.hom.app
        ((sheafCompose (etaleTopology Z.toSchPseudofunctor) (forget CommRingCat.{u + 1})).obj
          (structureSheafCommRing Z.toSchPseudofunctor)) =
    structureTranspose (inducedEtaleRingedToposMorphism g hX hY).geometric
        (inducedEtaleRingedToposMorphism g hX hY).structureMap ≫
      (inducedEtaleRingedToposMorphism g hX hY).geometric.R.map
        (structureTranspose (inducedEtaleRingedToposMorphism f hY hZ).geometric
          (inducedEtaleRingedToposMorphism f hY hZ).structureMap) := by
  refine sheafRing_hom_ext (structurePresheaf X.toSchPseudofunctor) _ _ fun V s => ?_
  obtain ⟨V⟩ := V
  change ((etaleRingedToposCompositionIso g f hX hY hZ).toGeometricIso.beta.hom.app _).hom.app (op V)
      ((structureTranspose (inducedEtaleRingedToposMorphism (f.vcomp g) hX hZ).geometric
        (inducedEtaleRingedToposMorphism (f.vcomp g) hX hZ).structureMap).hom.app (op V)
        ((toSheafify (etaleTopology X.toSchPseudofunctor)
          (structurePresheaf X.toSchPseudofunctor)).app (op V) s)) =
    ((inducedEtaleGeometricMorphism g hX hY).R.map
        (structureTranspose (inducedEtaleRingedToposMorphism f hY hZ).geometric
          (inducedEtaleRingedToposMorphism f hY hZ).structureMap)).hom.app (op V)
      ((structureTranspose (inducedEtaleRingedToposMorphism g hX hY).geometric
        (inducedEtaleRingedToposMorphism g hX hY).structureMap).hom.app (op V)
        ((toSheafify (etaleTopology X.toSchPseudofunctor)
          (structurePresheaf X.toSchPseudofunctor)).app (op V) s))
  rw [structureTranspose_toSheafify, structureTranspose_toSheafify]
  refine Eq.trans ?_ (inducedEtaleGeometricMorphism_R_map_app g hX hY _ V
    (sectionwiseValue g hX hY V s)).symm
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  obtain ⟨U⟩ := U
  ext s₁
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext W
  obtain ⟨W⟩ := W
  ext t
  refine (etaleRingedToposCompositionIso_beta_apply g f hX hY hZ _ V
    (sectionwiseValue (f.vcomp g) hX hZ V s) U s₁ W t).trans ?_
  refine (sectionwiseValue_hom_app_apply (f.vcomp g) hX hZ V s (op W) _).trans ?_
  change _ = ((structureTranspose (inducedEtaleRingedToposMorphism f hY hZ).geometric
      (inducedEtaleRingedToposMorphism f hY hZ).structureMap).hom.app (op U)
    ((sectionwiseValue g hX hY V s).hom.app (op U) s₁)).hom.app (op W) t
  rw [sectionwiseValue_hom_app_apply, structureTranspose_toSheafify]
  refine Eq.trans ?_ (sectionwiseValue_hom_app_apply f hY hZ U _ (op W) t).symm
  exact congrArg _ (globalFunctionsMap_comp_apply _ _ _).symm

/-- The chain rule for section equations along abstract ringed-topos morphisms, module pullback
adjunctions and compatible composition comparisons. -/
private theorem sectionEquation_chain
    {C₀ C₁ C₂ : Type (u + 1)} [SmallCategory C₀] [SmallCategory C₁] [SmallCategory C₂]
    {J₀ : GrothendieckTopology C₀} {J₁ : GrothendieckTopology C₁} {J₂ : GrothendieckTopology C₂}
    {O₀ : Sheaf J₀ CommRingCat.{u + 1}} {O₁ : Sheaf J₁ CommRingCat.{u + 1}}
    {O₂ : Sheaf J₂ CommRingCat.{u + 1}}
    (rf : Sheaf.RingedToposMorphism O₁ O₀) (rg : Sheaf.RingedToposMorphism O₂ O₁)
    (rh : Sheaf.RingedToposMorphism O₂ O₀)
    (β : rh.geometric.R ⟶ rf.geometric.R ⋙ rg.geometric.R) [∀ F, Mono (β.app F)]
    (compat : structureTranspose rh.geometric rh.structureMap ≫
        β.app ((sheafCompose J₀ (forget CommRingCat.{u + 1})).obj O₀) =
      structureTranspose rg.geometric rg.structureMap ≫
        rg.geometric.R.map (structureTranspose rf.geometric rf.structureMap))
    {M₀ : SheafOfModules.{u + 1} (ringCatSheaf O₀)}
    {M₁ : SheafOfModules.{u + 1} (ringCatSheaf O₁)}
    {M₂ : SheafOfModules.{u + 1} (ringCatSheaf O₂)}
    (δ₀ : (sheafCompose J₀ (forget CommRingCat.{u + 1})).obj O₀ ⟶ (SheafOfModules.toSheaf (ringCatSheaf O₀) ⋙
      sheafCompose J₀ (forget AddCommGrpCat.{u + 1})).obj M₀)
    (δ₁ : (sheafCompose J₁ (forget CommRingCat.{u + 1})).obj O₁ ⟶ (SheafOfModules.toSheaf (ringCatSheaf O₁) ⋙
      sheafCompose J₁ (forget AddCommGrpCat.{u + 1})).obj M₁)
    (δ₂ : (sheafCompose J₂ (forget CommRingCat.{u + 1})).obj O₂ ⟶ (SheafOfModules.toSheaf (ringCatSheaf O₂) ⋙
      sheafCompose J₂ (forget AddCommGrpCat.{u + 1})).obj M₂)
    {Lf : SheafOfModules.{u + 1} (ringCatSheaf O₁) ⥤ SheafOfModules.{u + 1} (ringCatSheaf O₀)}
    {Lg : SheafOfModules.{u + 1} (ringCatSheaf O₂) ⥤ SheafOfModules.{u + 1} (ringCatSheaf O₁)}
    {Lh : SheafOfModules.{u + 1} (ringCatSheaf O₂) ⥤ SheafOfModules.{u + 1} (ringCatSheaf O₀)}
    (adjf : Lf ⊣ Sheaf.moduleDirectImage rf) (adjg : Lg ⊣ Sheaf.moduleDirectImage rg)
    (adjh : Lh ⊣ Sheaf.moduleDirectImage rh) (θ : Lg ⋙ Lf ≅ Lh)
    (hθ : (SheafOfModules.toSheaf (ringCatSheaf O₂) ⋙
      sheafCompose J₂ (forget AddCommGrpCat.{u + 1})).map ((conjugateIsoEquiv adjh (adjg.comp adjf) θ).hom.app M₀) =
      β.app ((SheafOfModules.toSheaf (ringCatSheaf O₀) ⋙
      sheafCompose J₀ (forget AddCommGrpCat.{u + 1})).obj M₀))
    (dg : Lg.obj M₂ ⟶ M₁) (df : Lf.obj M₁ ⟶ M₀)
    (hg : δ₂ ≫ (show (SheafOfModules.toSheaf (ringCatSheaf O₂) ⋙
      sheafCompose J₂ (forget AddCommGrpCat.{u + 1})).obj M₂ ⟶ rg.geometric.R.obj ((SheafOfModules.toSheaf (ringCatSheaf O₁) ⋙
      sheafCompose J₁ (forget AddCommGrpCat.{u + 1})).obj M₁) from
          (SheafOfModules.toSheaf (ringCatSheaf O₂) ⋙
      sheafCompose J₂ (forget AddCommGrpCat.{u + 1})).map (adjg.homEquiv _ _ dg)) =
        structureTranspose rg.geometric rg.structureMap ≫ rg.geometric.R.map δ₁)
    (hf : δ₁ ≫ (show (SheafOfModules.toSheaf (ringCatSheaf O₁) ⋙
      sheafCompose J₁ (forget AddCommGrpCat.{u + 1})).obj M₁ ⟶ rf.geometric.R.obj ((SheafOfModules.toSheaf (ringCatSheaf O₀) ⋙
      sheafCompose J₀ (forget AddCommGrpCat.{u + 1})).obj M₀) from
          (SheafOfModules.toSheaf (ringCatSheaf O₁) ⋙
      sheafCompose J₁ (forget AddCommGrpCat.{u + 1})).map (adjf.homEquiv _ _ df)) =
        structureTranspose rf.geometric rf.structureMap ≫ rf.geometric.R.map δ₀) :
    δ₂ ≫ (show (SheafOfModules.toSheaf (ringCatSheaf O₂) ⋙
      sheafCompose J₂ (forget AddCommGrpCat.{u + 1})).obj M₂ ⟶ rh.geometric.R.obj ((SheafOfModules.toSheaf (ringCatSheaf O₀) ⋙
      sheafCompose J₀ (forget AddCommGrpCat.{u + 1})).obj M₀) from
        (SheafOfModules.toSheaf (ringCatSheaf O₂) ⋙
      sheafCompose J₂ (forget AddCommGrpCat.{u + 1})).map (adjh.homEquiv _ _ (θ.inv.app M₂ ≫ Lf.map dg ≫ df))) =
      structureTranspose rh.geometric rh.structureMap ≫ rh.geometric.R.map δ₀ := by
  refine sectionEquation_comp β hg hf compat ?_
  have hdirect : (SheafOfModules.toSheaf (ringCatSheaf O₂) ⋙
      sheafCompose J₂ (forget AddCommGrpCat.{u + 1})).map ((Sheaf.moduleDirectImage rg).map (adjf.homEquiv _ _ df)) =
      rg.geometric.R.map (show (SheafOfModules.toSheaf (ringCatSheaf O₁) ⋙
      sheafCompose J₁ (forget AddCommGrpCat.{u + 1})).obj M₁ ⟶ rf.geometric.R.obj ((SheafOfModules.toSheaf (ringCatSheaf O₀) ⋙
      sheafCompose J₀ (forget AddCommGrpCat.{u + 1})).obj M₀) from
        (SheafOfModules.toSheaf (ringCatSheaf O₁) ⋙
      sheafCompose J₁ (forget AddCommGrpCat.{u + 1})).map (adjf.homEquiv _ _ df)) := by
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext V
    ext z
    exact Sheaf.moduleDirectImage_map_app rg (adjf.homEquiv _ _ df) V z
  have h := congrArg (fun m => (SheafOfModules.toSheaf (ringCatSheaf O₂) ⋙
      sheafCompose J₂ (forget AddCommGrpCat.{u + 1})).map m) (homEquiv_comp_mate adjg adjf adjh θ dg df)
  simp only [Functor.map_comp ((SheafOfModules.toSheaf (ringCatSheaf O₂) ⋙
      sheafCompose J₂ (forget AddCommGrpCat.{u + 1})))] at h
  rw [hθ, hdirect] at h
  exact h

/-- The section equation for a module map into a direct image, as one equation of morphisms of
sheaves of sets. -/
private theorem moduleSectionEquation_iff
    {C D : Type (u + 1)} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {R : Sheaf J CommRingCat.{u + 1}} {T : Sheaf K CommRingCat.{u + 1}}
    (φ : Sheaf.RingedToposMorphism R T) {S : Sheaf J CommRingCat.{u + 1}}
    {S' : Sheaf K CommRingCat.{u + 1}} (α : S ⟶ R) (α' : S' ⟶ T)
    {M : SheafOfModules.{u + 1} (ringCatSheaf R)} {M' : SheafOfModules.{u + 1} (ringCatSheaf T)}
    (d : PresheafOfModulesOfCommRing.Derivation' M.val α.hom)
    (d' : PresheafOfModulesOfCommRing.Derivation' M'.val α'.hom)
    (t : M ⟶ (Sheaf.moduleDirectImage φ).obj M') :
    (∀ (V : C) (U : D)
        (a : (φ.geometric.L.obj ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V))).obj.obj
          (op U))
        (b : R.obj.obj (op V)),
      evaluateDirectImageSection
          (F := (SheafOfModules.toSheaf (ringCatSheaf T) ⋙
            sheafCompose K (forget AddCommGrpCat.{u + 1})).obj M')
          φ.geometric a (t.val.app (op V) (d.d b)) =
        d'.d (cotangentPulledBackRingSections φ.geometric φ.structureMap a b)) ↔
      derivationSheafHom α M d ≫
          (show (SheafOfModules.toSheaf (ringCatSheaf R) ⋙
              sheafCompose J (forget AddCommGrpCat.{u + 1})).obj M ⟶
              φ.geometric.R.obj ((SheafOfModules.toSheaf (ringCatSheaf T) ⋙
                sheafCompose K (forget AddCommGrpCat.{u + 1})).obj M') from
            (SheafOfModules.toSheaf (ringCatSheaf R) ⋙
              sheafCompose J (forget AddCommGrpCat.{u + 1})).map t) =
        structureTranspose φ.geometric φ.structureMap ≫
          φ.geometric.R.map (derivationSheafHom α' M' d') := by
  have key : ∀ (V : C) (b : R.obj.obj (op V)),
      (show (φ.geometric.R.obj ((SheafOfModules.toSheaf (ringCatSheaf T) ⋙
          sheafCompose K (forget AddCommGrpCat.{u + 1})).obj M')).obj.obj (op V) from
        t.val.app (op V) (d.d b)) =
      (show (SheafOfModules.toSheaf (ringCatSheaf R) ⋙
              sheafCompose J (forget AddCommGrpCat.{u + 1})).obj M ⟶
              φ.geometric.R.obj ((SheafOfModules.toSheaf (ringCatSheaf T) ⋙
                sheafCompose K (forget AddCommGrpCat.{u + 1})).obj M') from
            (SheafOfModules.toSheaf (ringCatSheaf R) ⋙
              sheafCompose J (forget AddCommGrpCat.{u + 1})).map t).hom.app (op V)
        ((derivationSheafHom α M d).hom.app (op V) b) := fun V b => rfl
  refine Iff.trans ?_ (sectionEquation_iff φ.geometric φ.structureMap (derivationSheafHom α M d)
    (derivationSheafHom α' M' d') _)
  refine forall_congr' fun V => forall_congr' fun U => forall_congr' fun a =>
    forall_congr' fun b => ?_
  exact Iff.of_eq (congrArg₂ (· = ·)
    (congrArg (evaluateDirectImageSection
      (F := (SheafOfModules.toSheaf (ringCatSheaf T) ⋙
        sheafCompose K (forget AddCommGrpCat.{u + 1})).obj M') φ.geometric a) (key V b)) rfl)

/-- Chain rule on the universal derivations, with the canonical composition
comparison on the small étale sites. -/
@[blueprint "dm_relative_differential_chain_rule"]
theorem dmRelativeDifferentialChainRule {B₀ B₁ B₂ X₀ X₁ X₂ : StackInGroupoids.{u}}
    (b₀ : IsDeligneMumford B₀) (b₁ : IsDeligneMumford B₁) (b₂ : IsDeligneMumford B₂)
    (x₀ : IsDeligneMumford X₀) (x₁ : IsDeligneMumford X₁) (x₂ : IsDeligneMumford X₂)
    (p₀ : StackInGroupoids.Hom X₀ B₀) (p₁ : StackInGroupoids.Hom X₁ B₁)
    (p₂ : StackInGroupoids.Hom X₂ B₂) (f : StackInGroupoids.Hom X₀ X₁)
    (g : StackInGroupoids.Hom X₁ X₂)
    {df dg} (hf : DmRelativeDifferentialOnSections b₁ x₁ b₀ x₀ p₁ p₀ f df)
    (hg : DmRelativeDifferentialOnSections b₂ x₂ b₁ x₁ p₂ p₁ g dg) :
    DmRelativeDifferentialOnSections b₂ x₂ b₀ x₀ p₂ p₀ (f.vcomp g)
      ((dmModulePullbackComp f g x₀ x₁ x₂).inv.app _ ≫
        (dmModulePullback f x₁ x₀).map dg ≫ df) := by
  rw [dmRelativeDifferentialOnSections_iff] at hf hg ⊢
  have ef := (moduleSectionEquation_iff (inducedEtaleRingedToposMorphism f x₁ x₀)
    (inducedEtaleRingedToposMorphism p₁ b₁ x₁).structureMap
    (inducedEtaleRingedToposMorphism p₀ b₀ x₀).structureMap
    (sheafDifferentialPair (inducedEtaleRingedToposMorphism p₁ b₁ x₁).structureMap).2
    (sheafDifferentialPair (inducedEtaleRingedToposMorphism p₀ b₀ x₀).structureMap).2
    ((dmModulePullbackAdj f x₁ x₀).homEquiv _ _ df)).1 hf
  have eg := (moduleSectionEquation_iff (inducedEtaleRingedToposMorphism g x₂ x₁)
    (inducedEtaleRingedToposMorphism p₂ b₂ x₂).structureMap
    (inducedEtaleRingedToposMorphism p₁ b₁ x₁).structureMap
    (sheafDifferentialPair (inducedEtaleRingedToposMorphism p₂ b₂ x₂).structureMap).2
    (sheafDifferentialPair (inducedEtaleRingedToposMorphism p₁ b₁ x₁).structureMap).2
    ((dmModulePullbackAdj g x₂ x₁).homEquiv _ _ dg)).1 hg
  have h := sectionEquation_chain (inducedEtaleRingedToposMorphism f x₁ x₀)
    (inducedEtaleRingedToposMorphism g x₂ x₁) (inducedEtaleRingedToposMorphism (f.vcomp g) x₂ x₀)
    (etaleRingedToposCompositionIso g f x₂ x₁ x₀).toGeometricIso.beta.hom
    (structureTranspose_composition_compat g f x₂ x₁ x₀) _ _ _
    (dmModulePullbackAdj f x₁ x₀) (dmModulePullbackAdj g x₂ x₁)
    (dmModulePullbackAdj (f.vcomp g) x₂ x₀) (dmModulePullbackComp f g x₀ x₁ x₂)
    (toSheaf_dmModulePullbackComp_conjugate f g x₀ x₁ x₂ _) dg df eg ef
  exact (moduleSectionEquation_iff (inducedEtaleRingedToposMorphism (f.vcomp g) x₂ x₀)
    (inducedEtaleRingedToposMorphism p₂ b₂ x₂).structureMap
    (inducedEtaleRingedToposMorphism p₀ b₀ x₀).structureMap
    (sheafDifferentialPair (inducedEtaleRingedToposMorphism p₂ b₂ x₂).structureMap).2
    (sheafDifferentialPair (inducedEtaleRingedToposMorphism p₀ b₀ x₀).structureMap).2
    ((dmModulePullbackAdj (f.vcomp g) x₂ x₀).homEquiv _ _
      ((dmModulePullbackComp f g x₀ x₁ x₂).inv.app _ ≫
        (dmModulePullback f x₁ x₀).map dg ≫ df))).2 h

end HodgeAtoms
