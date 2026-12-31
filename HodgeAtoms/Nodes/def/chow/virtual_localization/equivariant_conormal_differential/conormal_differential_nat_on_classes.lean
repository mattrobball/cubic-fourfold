module

public import HodgeAtoms.Nodes.Concepts.dm_relative_differential_on_sections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackTwoIso
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.linearization_public.dmConormalBaseChange
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.linearization_public.dmConormalDifferential
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_two_cell_iso
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.dmModulePullbackAdj
import HodgeAtoms.Nodes.Concepts.dm_relative_differential_on_sections.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.conormal_module.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.is_dm_conormal_differential.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.evaluation_square
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change.dmConormalBaseChangeRingMap.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.module_pullback_square_mate
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.inverse_image_section_locally_pulled_back
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.qc_face_cartesian.pullback_point_values
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.dm_ring_lift.base_ring_map_pulled_sections

/-!
# The conormal differential on the class of a pulled-back function, across a square
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u w

set_option backward.isDefEq.respectTransparency false

set_option quotPrecheck false in
/-- The map from a sheafified representable given by a section. -/
local notation "SecMap" J:max U:max F:max x:max =>
  ((sheafificationAdjunction J (Type _)).homEquiv (yoneda.obj U) F).symm (yonedaEquiv.symm x)

/-- Composing the map given by a section with a map of sheaves gives the map of its image. -/
theorem sheafifiedYonedaMap_comp {C : Type w} [SmallCategory C] (J : GrothendieckTopology C) {U : C}
    {F G : Sheaf J (Type w)} (x : F.obj.obj (op U)) (k : F ⟶ G) :
    SecMap J U F x ≫ k = SecMap J U G (k.hom.app (op U) x) := by
  refine ((sheafificationAdjunction J (Type w)).homEquiv_naturality_right_symm
    (yonedaEquiv.symm x) k).symm.trans ?_
  refine congrArg ((sheafificationAdjunction J (Type w)).homEquiv (yoneda.obj U) G).symm ?_
  exact yonedaEquiv_symm_naturality_right _ _ _

/-- Evaluating the unit at a section is the inverse image of the map given by the section. -/
theorem evaluateDirectImageSection_unit {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D} (g : GeometricMorphism J K)
    {F : Sheaf J (Type w)} {W : C} {V : D}
    (a : (g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj W))).obj.obj (op V))
    (s : F.obj.obj (op W)) :
    evaluateDirectImageSection (F := g.L.obj F) g a ((g.adj.unit.app F).hom.app (op W) s) =
      (g.L.map (SecMap J W F s)).hom.app (op V) a := by
  have h := evaluateDirectImageSection_transpose g (𝟙 (g.L.obj F)) a s
  rw [Adjunction.homEquiv_id] at h
  refine h.trans ?_
  rw [Category.comp_id]

/-- Restriction of the module of conormal classes. -/
theorem dmConormalClass_restrict {F X : StackInGroupoids.{u}} (hF : IsDeligneMumford F)
    (hX : IsDeligneMumford X) (i : StackInGroupoids.Hom F X)
    {V V₁ : AlgebraicSpaceEtaleObject F.toSchPseudofunctor} (v : V₁ ⟶ V)
    (x : (cotangentKernelInSourceRing.{u + 1}
      (inducedEtaleRingedToposMorphism i hX hF).structureMap).val.obj (op V)) :
    (dmConormalModule i hX hF).val.map v.op (dmConormalClass i hX hF V x) =
      dmConormalClass i hX hF V₁ ((cotangentKernelInSourceRing.{u + 1}
        (inducedEtaleRingedToposMorphism i hX hF).structureMap).val.map v.op x) := by
  obtain ⟨e₁, he₁⟩ := dmConormalClass_homEquiv i hX hF (dmConormalModule i hX hF)
  have h := congrArg (fun m => m x) ((e₁ (𝟙 _)).val.naturality v.op)
  exact (congrArg (fun z => (dmConormalModule i hX hF).val.map v.op z)
      (he₁ (𝟙 _) V x)).symm.trans (h.symm.trans (he₁ (𝟙 _) V₁ _))

/-- Restriction commutes with the inclusion of the kernel. -/
theorem dmConormalKernelInclusion_restrict {F X : StackInGroupoids.{u}}
    (hF : IsDeligneMumford F) (hX : IsDeligneMumford X) (i : StackInGroupoids.Hom F X)
    {V V₁ : AlgebraicSpaceEtaleObject F.toSchPseudofunctor} (v : V₁ ⟶ V)
    (x : (cotangentKernelInSourceRing.{u + 1}
      (inducedEtaleRingedToposMorphism i hX hF).structureMap).val.obj (op V)) :
    dmConormalKernelInclusion i hX hF V₁ ((cotangentKernelInSourceRing.{u + 1}
        (inducedEtaleRingedToposMorphism i hX hF).structureMap).val.map v.op x) =
      (dmConormalAmbientRing i hX hF).obj.map v.op (dmConormalKernelInclusion i hX hF V x) := by
  rw [dmConormalKernelInclusion_def, dmConormalKernelInclusion_def]
  exact congrArg (fun m => m x) ((kernel.ι (SheafOfModules.unitToPushforwardObjUnit.{u + 1}
    (F := 𝟭 _) ((sheafCompose (etaleTopology F.toSchPseudofunctor)
      (forget₂ CommRingCat RingCat.{u + 1})).map (inducedEtaleRingedToposMorphism i hX hF).structureMap ≫
      (Functor.sheafPushforwardContinuousId RingCat.{u + 1}
        (etaleTopology F.toSchPseudofunctor)).inv.app
        (ringCatSheaf (structureSheafCommRing F.toSchPseudofunctor))))).val.naturality v.op)

/-- Restriction of a pulled-back function is pullback along the restricted point. -/
theorem cotangentPulledBackRingSections_restrict_point {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D} (g : GeometricMorphism J K)
    {A : Sheaf J CommRingCat.{w}} {B : Sheaf K CommRingCat.{w}}
    (α : (Sheaf.ringedInverseImage g).obj A ⟶ B) {W : C} {V V₁ : D} (v : V₁ ⟶ V)
    (a : (g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj W))).obj.obj (op V))
    (s : A.obj.obj (op W)) :
    B.obj.map v.op (cotangentPulledBackRingSections g α a s) =
      cotangentPulledBackRingSections g α
        ((g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj W))).obj.map v.op a) s := by
  have h₁ := evaluateDirectImageSection_ring g α a s
  have h₂ := evaluateDirectImageSection_ring g α
    ((g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj W))).obj.map v.op a) s
  refine Eq.trans ?_ h₂
  refine Eq.trans ?_ (evaluateDirectImageSection_point_map g
    ((sheafCompose K (forget CommRingCat.{w})).obj B) v a _).symm
  exact congrArg (((sheafCompose K (forget CommRingCat.{w})).obj B).obj.map v.op) h₁.symm

/-- The two ways to pull back a section of the base ring around a square of ringed topoi agree at
matching points. -/
private theorem pulledBackRingSections_square
    {C D C' D' : Type w} [SmallCategory C] [SmallCategory D] [SmallCategory C'] [SmallCategory D']
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {J' : GrothendieckTopology C'} {K' : GrothendieckTopology D'}
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    {R' : Sheaf J' CommRingCat.{w}} {S' : Sheaf K' CommRingCat.{w}}
    (f : Sheaf.RingedToposMorphism R S) (f' : Sheaf.RingedToposMorphism R' S')
    (h : Sheaf.RingedToposMorphism R R') (g : Sheaf.RingedToposMorphism S S')
    (e : Sheaf.RingedToposMorphism.Iso (f.comp g) (h.comp f'))
    {V : C} {U : D} {U' : C'} {W : D'}
    (σ : (f.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op U))
    (τ : (g.geometric.L.obj ((presheafToSheaf K (Type w)).obj (yoneda.obj U))).obj.obj (op W))
    (σ' : (h.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op U'))
    (τ' : (f'.geometric.L.obj ((presheafToSheaf J' (Type w)).obj (yoneda.obj U'))).obj.obj (op W))
    (hpt : (e.toGeometricIso.alpha.hom.app ((presheafToSheaf J (Type w)).obj
        (yoneda.obj V))).hom.app (op W)
      ((g.geometric.L.map (SecMap K U
        (f.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))) σ)).hom.app
          (op W) τ) =
      (f'.geometric.L.map (SecMap J' U'
        (h.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))) σ')).hom.app
          (op W) τ')
    (z : R.obj.obj (op V)) :
    cotangentPulledBackRingSections g.geometric
        (Sheaf.RingedToposMorphism.squareBaseRingMap f f' h g e).1 τ
        (cotangentPulledBackRingSections f.geometric (𝟙 _) σ z) =
      cotangentPulledBackRingSections f'.geometric (𝟙 _) τ'
        (cotangentPulledBackRingSections h.geometric h.structureMap σ' z) := by
  refine squareBaseRingMap_pulledBackRingSections f f' h g e σ τ σ' τ' ?_ z
  refine (sheafifiedYonedaMap_comp _ τ (g.geometric.L.map (SecMap K U
    (f.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))) σ) ≫
      e.toGeometricIso.alpha.hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj V)))).trans ?_
  exact (congrArg (fun z => SecMap K' W (f'.geometric.L.obj
    (h.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V)))) z) hpt).trans
      (sheafifiedYonedaMap_comp _ τ' _).symm

/-- In a square of Deligne-Mumford stacks, the function on `F'` attached to a point of the first
composite is the function attached to the matching point of the second composite, after restriction
along `v`. -/
private theorem dmConormalKernelInclusion_square_restrict
    {F X F' X' : StackInGroupoids.{u}}
    (hF : IsDeligneMumford F) (hX : IsDeligneMumford X)
    (hF' : IsDeligneMumford F') (hX' : IsDeligneMumford X')
    (i : StackInGroupoids.Hom F X)
    (q : StackInGroupoids.Hom X' X) (g : StackInGroupoids.Hom F' F)
    (i' : StackInGroupoids.Hom F' X')
    (c : (g ≫ i : F'.toSchPseudofunctor ⟶ X.toSchPseudofunctor) ≅ i' ≫ q)
    {V₁ : AlgebraicSpaceEtaleObject F.toSchPseudofunctor}
    {W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
    (a_i : ((inducedEtaleRingedToposMorphism i hX hF).geometric.L.obj
      ((presheafToSheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).obj
        (yoneda.obj W))).obj.obj (op V₁))
    (s : (structureSheafCommRing X.toSchPseudofunctor).obj.obj (op W))
    {x₁ : (cotangentKernelInSourceRing.{u + 1}
      (inducedEtaleRingedToposMorphism i hX hF).structureMap).val.obj (op V₁)}
    (hx₁ : dmConormalKernelInclusion i hX hF V₁ x₁ =
      dmConormalPulledBackFunction i hX hF a_i s)
    {V' U : AlgebraicSpaceEtaleObject F'.toSchPseudofunctor} (v : U ⟶ V')
    (a : ((inducedEtaleRingedToposMorphism g hF hF').geometric.L.obj
      ((presheafToSheaf (etaleTopology F.toSchPseudofunctor) (Type (u + 1))).obj
        (yoneda.obj V₁))).obj.obj (op V'))
    {x' : (cotangentKernelInSourceRing.{u + 1}
      (inducedEtaleRingedToposMorphism i' hX' hF').structureMap).val.obj (op V')}
    (hx' : dmConormalKernelInclusion i' hX' hF' V' x' =
      cotangentPulledBackRingSections (inducedEtaleRingedToposMorphism g hF hF').geometric
        (dmConormalBaseChangeRingMap hF hX hF' hX' i q g i' c) a
        (dmConormalKernelInclusion i hX hF V₁ x₁))
    {W' : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor}
    (a_j : ((inducedEtaleRingedToposMorphism i' hX' hF').geometric.L.obj
      ((presheafToSheaf (etaleTopology X'.toSchPseudofunctor) (Type (u + 1))).obj
        (yoneda.obj W'))).obj.obj (op U))
    (a_q : ((inducedEtaleRingedToposMorphism q hX hX').geometric.L.obj
      ((presheafToSheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).obj
        (yoneda.obj W))).obj.obj (op W'))
    (hpt : ((etaleRingedToposSquareIso hF hX hF' hX' i q g i' c).toGeometricIso.alpha.hom.app
        ((presheafToSheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).obj
          (yoneda.obj W))).hom.app (op U)
      (((inducedEtaleRingedToposMorphism g hF hF').geometric.L.map
        (SecMap (etaleTopology F.toSchPseudofunctor) V₁
          ((inducedEtaleRingedToposMorphism i hX hF).geometric.L.obj
            ((presheafToSheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).obj
              (yoneda.obj W))) a_i)).hom.app (op U)
        (((inducedEtaleRingedToposMorphism g hF hF').geometric.L.obj
          ((presheafToSheaf (etaleTopology F.toSchPseudofunctor) (Type (u + 1))).obj
            (yoneda.obj V₁))).obj.map v.op a)) =
      ((inducedEtaleRingedToposMorphism i' hX' hF').geometric.L.map
        (SecMap (etaleTopology X'.toSchPseudofunctor) W'
          ((inducedEtaleRingedToposMorphism q hX hX').geometric.L.obj
            ((presheafToSheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).obj
              (yoneda.obj W))) a_q)).hom.app (op U) a_j) :
    dmConormalKernelInclusion i' hX' hF' U
        ((cotangentKernelInSourceRing.{u + 1}
          (inducedEtaleRingedToposMorphism i' hX' hF').structureMap).val.map v.op x') =
      dmConormalPulledBackFunction i' hX' hF' a_j
        (cotangentPulledBackRingSections (inducedEtaleRingedToposMorphism q hX hX').geometric
          (inducedEtaleRingedToposMorphism q hX hX').structureMap a_q s) := by
  have h₁ := dmConormalKernelInclusion_restrict hF' hX' i' v x'
  have h₂ := cotangentPulledBackRingSections_restrict_point (inducedEtaleRingedToposMorphism g hF hF').geometric
    (dmConormalBaseChangeRingMap hF hX hF' hX' i q g i' c) v a
    (dmConormalKernelInclusion i hX hF V₁ x₁)
  refine h₁.trans ((congrArg _ hx').trans (h₂.trans ?_))
  rw [hx₁, dmConormalPulledBackFunction_def, dmConormalPulledBackFunction_def,
    dmConormalBaseChangeRingMap_eq_squareBaseRingMap]
  exact pulledBackRingSections_square _ _ _ _
    (etaleRingedToposSquareIso hF hX hF' hX' i q g i' c) a_i _ a_q a_j hpt s

/-- The transpose of the base change of the conormal differential, evaluated at the class of a
pulled-back function `s` and a point `a_u` of the first composite, is the differential of the
base change of `s` evaluated at the matching point of the second composite. -/
private theorem dmConormalDifferential_transpose_class
    {F X Y F' X' Y' : StackInGroupoids.{u}}
    (hF : IsDeligneMumford F) (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (hF' : IsDeligneMumford F') (hX' : IsDeligneMumford X') (hY' : IsDeligneMumford Y')
    (i : StackInGroupoids.Hom F X) (p : StackInGroupoids.Hom X Y)
    (q : StackInGroupoids.Hom X' X) (g : StackInGroupoids.Hom F' F)
    (i' : StackInGroupoids.Hom F' X') (p' : StackInGroupoids.Hom X' Y')
    (c : (g ≫ i : F'.toSchPseudofunctor ⟶ X.toSchPseudofunctor) ≅ i' ≫ q)
    (ψ : (dmModulePullback q hX hX').obj
        (sheafDifferentialPair (inducedEtaleRingedToposMorphism p hY hX).structureMap).1 ⟶
      (sheafDifferentialPair (inducedEtaleRingedToposMorphism p' hY' hX').structureMap).1)
    (hψ : DmRelativeDifferentialOnSections hY hX hY' hX' p p' q ψ)
    (hdSpec : IsDmConormalDifferential hF hX hY i p (dmConormalDifferential hF hX hY i p))
    {V₁ : AlgebraicSpaceEtaleObject F.toSchPseudofunctor}
    {W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
    (a_i : ((inducedEtaleRingedToposMorphism i hX hF).geometric.L.obj
      ((presheafToSheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).obj
        (yoneda.obj W))).obj.obj (op V₁))
    (s : (structureSheafCommRing X.toSchPseudofunctor).obj.obj (op W))
    {x₁ : (cotangentKernelInSourceRing.{u + 1}
      (inducedEtaleRingedToposMorphism i hX hF).structureMap).val.obj (op V₁)}
    (hx₁ : dmConormalKernelInclusion i hX hF V₁ x₁ =
      dmConormalPulledBackFunction i hX hF a_i s)
    {U : AlgebraicSpaceEtaleObject F'.toSchPseudofunctor}
    (a_u : ((inducedEtaleRingedToposMorphism g hF hF').geometric.L.obj
      ((presheafToSheaf (etaleTopology F.toSchPseudofunctor) (Type (u + 1))).obj
        (yoneda.obj V₁))).obj.obj (op U))
    {W' : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor}
    (a_j : ((inducedEtaleRingedToposMorphism i' hX' hF').geometric.L.obj
      ((presheafToSheaf (etaleTopology X'.toSchPseudofunctor) (Type (u + 1))).obj
        (yoneda.obj W'))).obj.obj (op U))
    (a_q : ((inducedEtaleRingedToposMorphism q hX hX').geometric.L.obj
      ((presheafToSheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).obj
        (yoneda.obj W))).obj.obj (op W'))
    (hpt : ((etaleRingedToposSquareIso hF hX hF' hX' i q g i' c).toGeometricIso.alpha.hom.app
        ((presheafToSheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).obj
          (yoneda.obj W))).hom.app (op U)
      (((inducedEtaleRingedToposMorphism g hF hF').geometric.L.map
        (SecMap (etaleTopology F.toSchPseudofunctor) V₁
          ((inducedEtaleRingedToposMorphism i hX hF).geometric.L.obj
            ((presheafToSheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).obj
              (yoneda.obj W))) a_i)).hom.app (op U) a_u) =
      ((inducedEtaleRingedToposMorphism i' hX' hF').geometric.L.map
        (SecMap (etaleTopology X'.toSchPseudofunctor) W'
          ((inducedEtaleRingedToposMorphism q hX hX').geometric.L.obj
            ((presheafToSheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).obj
              (yoneda.obj W))) a_q)).hom.app (op U) a_j)
    (φ : (dmModulePullback i hX hF).obj
        (sheafDifferentialPair (inducedEtaleRingedToposMorphism p hY hX).structureMap).1 ⟶
      (Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism g hF hF')).obj
        ((dmModulePullback i' hX' hF').obj
          (sheafDifferentialPair
            (inducedEtaleRingedToposMorphism p' hY' hX').structureMap).1))
    (hφ : φ = (dmModulePullbackAdj g hF hF').homEquiv _ _
        ((dmModulePullbackComp g i hF' hF hX ≪≫
          (by
            unfold dmModulePullback
            exact Sheaf.modulePullbackTwoIso.{u + 1}
              (etaleRingedToposTwoCellIso hX hF' c)) ≪≫
          (dmModulePullbackComp i' q hF' hX' hX).symm).hom.app
          (sheafDifferentialPair (inducedEtaleRingedToposMorphism p hY hX).structureMap).1 ≫
          (dmModulePullback i' hX' hF').map ψ)) :
    evaluateDirectImageSection
        (F := (SheafOfModules.toSheaf _ ⋙
          sheafCompose (etaleTopology F'.toSchPseudofunctor) (forget AddCommGrpCat.{u + 1})).obj
          ((dmModulePullback i' hX' hF').obj
            (sheafDifferentialPair
              (inducedEtaleRingedToposMorphism p' hY' hX').structureMap).1))
        (inducedEtaleRingedToposMorphism g hF hF').geometric a_u
        ((dmConormalDifferential hF hX hY i p ≫ φ).val.app (op V₁)
          (dmConormalClass i hX hF V₁ x₁)) =
      evaluateDirectImageSection
        (F := (SheafOfModules.toSheaf _ ⋙
          sheafCompose (etaleTopology F'.toSchPseudofunctor) (forget AddCommGrpCat.{u + 1})).obj
          ((dmModulePullback i' hX' hF').obj
            (sheafDifferentialPair
              (inducedEtaleRingedToposMorphism p' hY' hX').structureMap).1))
        (inducedEtaleRingedToposMorphism i' hX' hF').geometric a_j
        (((dmModulePullbackAdj i' hX' hF').unit.app
          (sheafDifferentialPair (inducedEtaleRingedToposMorphism p' hY' hX').structureMap).1).val.app
          (op W')
          ((sheafDifferentialPair (inducedEtaleRingedToposMorphism p' hY' hX').structureMap).2.d
            (cotangentPulledBackRingSections (inducedEtaleRingedToposMorphism q hX hX').geometric
              (inducedEtaleRingedToposMorphism q hX hX').structureMap a_q s))) := by
  have hψ' := (dmRelativeDifferentialOnSections_iff hY hX hY' hX' p p' q ψ).1 hψ W W' a_q s
  have hd := hdSpec.app_dmConormalClass W V₁ a_i s x₁ hx₁
  rw [dmEvaluateDirectImage_def] at hd
  have hsq := modulePullback_evaluation_square (inducedEtaleRingedToposMorphism i hX hF)
    (inducedEtaleRingedToposMorphism g hF hF') (inducedEtaleRingedToposMorphism q hX hX')
    (inducedEtaleRingedToposMorphism i' hX' hF')
    (etaleRingedToposSquareIso hF hX hF' hX' i q g i' c).toGeometricIso
    (dmModulePullbackAdj i hX hF) (dmModulePullbackAdj g hF hF') (dmModulePullbackAdj q hX hX')
    (dmModulePullbackAdj i' hX' hF') _ ψ
    (toSheaf_dmModulePullbackSquare_conjugate hF hX hF' hX' i q g i' c _)
    a_i a_u a_q a_j hpt
    ((sheafDifferentialPair (inducedEtaleRingedToposMorphism p hY hX).structureMap).2.d s)
  rw [← hφ] at hsq
  clear hφ hpt hdSpec hψ
  refine Eq.trans ?_ ((congrArg (fun z => evaluateDirectImageSection
    (F := (SheafOfModules.toSheaf _ ⋙
          sheafCompose (etaleTopology F'.toSchPseudofunctor) (forget AddCommGrpCat.{u + 1})).obj
          ((dmModulePullback i' hX' hF').obj
            (sheafDifferentialPair
              (inducedEtaleRingedToposMorphism p' hY' hX').structureMap).1))
    (inducedEtaleRingedToposMorphism g hF hF').geometric a_u (φ.val.app (op V₁) z)) hd).trans
      (hsq.trans (congrArg (fun z => evaluateDirectImageSection
        (F := (SheafOfModules.toSheaf _ ⋙
          sheafCompose (etaleTopology F'.toSchPseudofunctor) (forget AddCommGrpCat.{u + 1})).obj
          ((dmModulePullback i' hX' hF').obj
            (sheafDifferentialPair
              (inducedEtaleRingedToposMorphism p' hY' hX').structureMap).1))
        (inducedEtaleRingedToposMorphism i' hX' hF').geometric a_j
        (((dmModulePullbackAdj i' hX' hF').unit.app
          (sheafDifferentialPair
            (inducedEtaleRingedToposMorphism p' hY' hX').structureMap).1).val.app
          (op W') z)) hψ')))
  rfl

/-- In a square of Deligne-Mumford stacks, the conormal differential of the class of the base change
of a pulled-back function `s` is the value at the point `a` of the transpose of the base change of
the conormal differential. -/
theorem dmConormalDifferential_class_baseChange
    {F X Y F' X' Y' : StackInGroupoids.{u}}
    (hF : IsDeligneMumford F) (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (hF' : IsDeligneMumford F') (hX' : IsDeligneMumford X') (hY' : IsDeligneMumford Y')
    (i : StackInGroupoids.Hom F X) (p : StackInGroupoids.Hom X Y)
    (q : StackInGroupoids.Hom X' X) (g : StackInGroupoids.Hom F' F)
    (i' : StackInGroupoids.Hom F' X') (p' : StackInGroupoids.Hom X' Y')
    (c : (g ≫ i : F'.toSchPseudofunctor ⟶ X.toSchPseudofunctor) ≅ i' ≫ q)
    (ψ : (dmModulePullback q hX hX').obj
        (sheafDifferentialPair (inducedEtaleRingedToposMorphism p hY hX).structureMap).1 ⟶
      (sheafDifferentialPair (inducedEtaleRingedToposMorphism p' hY' hX').structureMap).1)
    (hψ : DmRelativeDifferentialOnSections hY hX hY' hX' p p' q ψ)
    (hdSpec : IsDmConormalDifferential hF hX hY i p (dmConormalDifferential hF hX hY i p))
    (hd'Spec : IsDmConormalDifferential hF' hX' hY' i' p'
      (dmConormalDifferential hF' hX' hY' i' p'))
    {V₁ : AlgebraicSpaceEtaleObject F.toSchPseudofunctor}
    {W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
    (a_i : ((inducedEtaleRingedToposMorphism i hX hF).geometric.L.obj
      ((presheafToSheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).obj
        (yoneda.obj W))).obj.obj (op V₁))
    (s : (structureSheafCommRing X.toSchPseudofunctor).obj.obj (op W))
    {x₁ : (cotangentKernelInSourceRing.{u + 1}
      (inducedEtaleRingedToposMorphism i hX hF).structureMap).val.obj (op V₁)}
    (hx₁ : dmConormalKernelInclusion i hX hF V₁ x₁ =
      dmConormalPulledBackFunction i hX hF a_i s)
    {V' : AlgebraicSpaceEtaleObject F'.toSchPseudofunctor}
    (a : ((inducedEtaleRingedToposMorphism g hF hF').geometric.L.obj
      ((presheafToSheaf (etaleTopology F.toSchPseudofunctor) (Type (u + 1))).obj
        (yoneda.obj V₁))).obj.obj (op V'))
    {x' : (cotangentKernelInSourceRing.{u + 1}
      (inducedEtaleRingedToposMorphism i' hX' hF').structureMap).val.obj (op V')}
    (hx' : dmConormalKernelInclusion i' hX' hF' V' x' =
      cotangentPulledBackRingSections (inducedEtaleRingedToposMorphism g hF hF').geometric
        (dmConormalBaseChangeRingMap hF hX hF' hX' i q g i' c) a
        (dmConormalKernelInclusion i hX hF V₁ x₁))
    (tR : dmConormalModule i hX hF ⟶
      (Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism g hF hF')).obj
        ((dmModulePullback i' hX' hF').obj
          (sheafDifferentialPair
            (inducedEtaleRingedToposMorphism p' hY' hX').structureMap).1))
    (htReq : tR = (dmConormalDifferential hF hX hY i p) ≫
      (dmModulePullbackAdj g hF hF').homEquiv _ _
        ((dmModulePullbackComp g i hF' hF hX ≪≫
          (by
            unfold dmModulePullback
            exact Sheaf.modulePullbackTwoIso.{u + 1}
              (etaleRingedToposTwoCellIso hX hF' c)) ≪≫
          (dmModulePullbackComp i' q hF' hX' hX).symm).hom.app
          (sheafDifferentialPair (inducedEtaleRingedToposMorphism p hY hX).structureMap).1 ≫
          (dmModulePullback i' hX' hF').map ψ)) :
    (dmConormalDifferential hF' hX' hY' i' p').val.app (op V')
        (dmConormalClass i' hX' hF' V' x') =
      evaluateDirectImageSection
        (F := (SheafOfModules.toSheaf _ ⋙
          sheafCompose (etaleTopology F'.toSchPseudofunctor) (forget AddCommGrpCat.{u + 1})).obj
          ((dmModulePullback i' hX' hF').obj
            (sheafDifferentialPair
              (inducedEtaleRingedToposMorphism p' hY' hX').structureMap).1))
        (inducedEtaleRingedToposMorphism g hF hF').geometric a
        (tR.val.app (op V₁) (dmConormalClass i hX hF V₁ x₁)) := by
  let ri := inducedEtaleRingedToposMorphism i hX hF
  let rg := inducedEtaleRingedToposMorphism g hF hF'
  let rq := inducedEtaleRingedToposMorphism q hX hX'
  let ri' := inducedEtaleRingedToposMorphism i' hX' hF'
  let Ω := sheafDifferentialPair (inducedEtaleRingedToposMorphism p hY hX).structureMap
  let Ω' := sheafDifferentialPair (inducedEtaleRingedToposMorphism p' hY' hX').structureMap
  let N := (dmModulePullback i' hX' hF').obj Ω'.1
  let NT := (SheafOfModules.toSheaf _ ⋙
    sheafCompose (etaleTopology F'.toSchPseudofunctor) (forget AddCommGrpCat.{u + 1})).obj N
  let e := etaleRingedToposSquareIso hF hX hF' hX' i q g i' c
  let Q := (presheafToSheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).obj (yoneda.obj W)
  let ℓ := rg.geometric.L.map (SecMap (etaleTopology F.toSchPseudofunctor) V₁
    (ri.geometric.L.obj Q) a_i) ≫ e.toGeometricIso.alpha.hom.app Q
  let b : (ri'.geometric.L.obj (rq.geometric.L.obj Q)).obj.obj (op V') := ℓ.hom.app (op V') a
  have hsep := ((isSheaf_iff_isSheaf_of_type (etaleTopology F'.toSchPseudofunctor) NT.obj).mp
    NT.property _ (inverseImage_section_locally_pulledBack ri'.geometric (rq.geometric.L.obj Q)
      V' b)).isSeparatedFor
  refine hsep.ext fun U v hv => ?_
  obtain ⟨W', a_j, a_q, hb⟩ := hv
  let a_u := (rg.geometric.L.obj ((presheafToSheaf (etaleTopology F.toSchPseudofunctor)
    (Type (u + 1))).obj (yoneda.obj V₁))).obj.map v.op a
  -- the two pairs of points of the square match
  have hpt : (e.toGeometricIso.alpha.hom.app Q).hom.app (op U)
      ((rg.geometric.L.map (SecMap (etaleTopology F.toSchPseudofunctor) V₁
        (ri.geometric.L.obj Q) a_i)).hom.app (op U) a_u) =
      (ri'.geometric.L.map (SecMap (etaleTopology X'.toSchPseudofunctor) W'
        (rq.geometric.L.obj Q) a_q)).hom.app (op U) a_j :=
    (NatTrans.naturality_apply ℓ.hom v.op a).trans (hb.trans (evaluateDirectImageSection_unit ri'.geometric a_j a_q))
  let s' := cotangentPulledBackRingSections rq.geometric rq.structureMap a_q s
  let x'' := (cotangentKernelInSourceRing.{u + 1} ri'.structureMap).val.map v.op x'
  have hx'' : dmConormalKernelInclusion i' hX' hF' U x'' =
      dmConormalPulledBackFunction i' hX' hF' a_j s' := 
    dmConormalKernelInclusion_square_restrict hF hX hF' hX' i q g i' c a_i s hx₁ v a hx'
      a_j a_q hpt
  -- the left side
  have hL : N.val.map v.op ((dmConormalDifferential hF' hX' hY' i' p').val.app (op V')
        (dmConormalClass i' hX' hF' V' x')) =
      dmEvaluateDirectImage i' hX' hF' N a_j
        (((dmModulePullbackAdj i' hX' hF').unit.app Ω'.1).val.app (op W') (Ω'.2.d s')) := by
    refine Eq.trans ?_ (hd'Spec.app_dmConormalClass W' U a_j s' x'' hx'')
    refine (congrArg (fun m => m (dmConormalClass i' hX' hF' V' x'))
      ((dmConormalDifferential hF' hX' hY' i' p').val.naturality v.op)).symm.trans ?_
    exact congrArg ((dmConormalDifferential hF' hX' hY' i' p').val.app (op U))
      (dmConormalClass_restrict hF' hX' i' v x')
  -- the right side
  refine hL.trans ?_
  refine Eq.trans ?_ (evaluateDirectImageSection_point_map rg.geometric NT v a _)
  subst htReq
  rw [dmEvaluateDirectImage_def]
  exact (dmConormalDifferential_transpose_class hF hX hY hF' hX' hY' i p q g i' p' c ψ hψ hdSpec
    a_i s hx₁ a_u a_j a_q hpt _ rfl).symm

end HodgeAtoms
