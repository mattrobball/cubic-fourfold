module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.etale_square_pasting
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.linearization_public.dmConormalBaseChange
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.ringed_topos_cotangent_base_change_of_ring_paste
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.comp_assoc.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.inverse_image_composition_underlying
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.conormal_differential_nat
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.conormal_differential_nat_on_classes
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.evaluation_square
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.inverse_image_section_locally_pulled_back
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.conormal_module.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change.dmConormalBaseChangeRingMap.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change.IsDmConormalBaseChange.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.ringed_topos_chart_cell_base_ring_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.qc_face_cartesian.pullback_point_values

/-!
# Pasting law for the conormal base change

For two adjacent 2-commutative squares of Deligne-Mumford stacks the conormal base change of the
outer square is the composite of the two conormal base changes.
-/

public noncomputable section

open CategoryTheory Limits Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u w

set_option backward.isDefEq.respectTransparency false

set_option quotPrecheck false in
/-- The map from a sheafified representable given by a section. -/
local notation "SecMap" J:max U:max F:max x:max =>
  ((sheafificationAdjunction J (Type _)).homEquiv (yoneda.obj U) F).symm (yonedaEquiv.symm x)

/-- Pulling back a section of a sheaf of rings along a point of a composite of geometric morphisms
agrees with pulling it back along two successive points. -/
private theorem pulledBackRingSections_comp_iso
    {C D E : Type w} [SmallCategory C] [SmallCategory D] [SmallCategory E]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D} {K' : GrothendieckTopology E}
    {A : Sheaf J CommRingCat.{w}} {B : Sheaf K CommRingCat.{w}} {B' : Sheaf K' CommRingCat.{w}}
    (g : GeometricMorphism J K) (g' : GeometricMorphism K K') (k : GeometricMorphism J K')
    (e : GeometricMorphism.Iso k (g.comp g')) (a : (Sheaf.ringedInverseImage g).obj A ⟶ B)
    (a' : (Sheaf.ringedInverseImage g').obj B ⟶ B') (b : (Sheaf.ringedInverseImage k).obj A ⟶ B')
    (hb : (sheafCompose K' (forget CommRingCat.{w})).map b =
      e.alpha.hom.app ((sheafCompose J (forget CommRingCat.{w})).obj A) ≫
        g'.L.map ((sheafCompose K (forget CommRingCat.{w})).map a) ≫
          (sheafCompose K' (forget CommRingCat.{w})).map a')
    {V : C} {U : D} {W : E}
    (σ : (g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op U))
    (τ : (g'.L.obj ((presheafToSheaf K (Type w)).obj (yoneda.obj U))).obj.obj (op W))
    (p : (k.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op W))
    (H : (e.alpha.hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).hom.app (op W) p =
      (g'.L.map (SecMap K U (g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))) σ)).hom.app
        (op W) τ) (z : A.obj.obj (op V)) :
    cotangentPulledBackRingSections k b p z =
      cotangentPulledBackRingSections g' a' τ (cotangentPulledBackRingSections g a σ z) := by
  let ℓ := SecMap J V ((sheafCompose J (forget CommRingCat.{w})).obj A) z
  let φ := (sheafCompose K (forget CommRingCat.{w})).map a
  let φ' := (sheafCompose K' (forget CommRingCat.{w})).map a'
  refine (pulledBackRingSections_eval k b p z).symm.trans ?_
  refine Eq.trans ?_ (pulledBackRingSections_eval g' a' τ _)
  have h₁ : SecMap K U (g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))) σ ≫
      (g.L.map ℓ ≫ φ) = SecMap K U ((sheafCompose K (forget CommRingCat.{w})).obj B)
        (cotangentPulledBackRingSections g a σ z) :=
    (sheafifiedYonedaMap_comp K σ (g.L.map ℓ ≫ φ)).trans
      (congrArg (fun x => SecMap K U ((sheafCompose K (forget CommRingCat.{w})).obj B) x)
        (pulledBackRingSections_eval g a σ z))
  have h₂ : k.L.map ℓ ≫ (sheafCompose K' (forget CommRingCat.{w})).map b =
      e.alpha.hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj V)) ≫
        g'.L.map (g.L.map ℓ ≫ φ) ≫ φ' := by
    have hn : k.L.map ℓ ≫ e.alpha.hom.app ((sheafCompose J (forget CommRingCat.{w})).obj A) =
        e.alpha.hom.app _ ≫ g'.L.map (g.L.map ℓ) := e.alpha.hom.naturality ℓ
    rw [hb, ← Category.assoc, hn, Functor.map_comp]
    simp only [Category.assoc]
    rfl
  refine (congrArg (fun m => m.hom.app (op W) p) h₂).trans ?_
  refine (congrArg (fun x => φ'.hom.app (op W) ((g'.L.map (g.L.map ℓ ≫ φ)).hom.app (op W) x))
    H).trans ?_
  refine congrArg (fun x => φ'.hom.app (op W) x) ?_
  exact congrArg (fun m => m.hom.app (op W) τ)
    ((g'.L.map_comp _ _).symm.trans (congrArg (fun m => g'.L.map m) h₁))

/-- The base ring map of the outer square on underlying sheaves of sets. -/
private theorem dmConormalBaseChangeRingMap_paste_forget
    {F X F' X' F'' X'' : StackInGroupoids.{u}}
    (hF : IsDeligneMumford F) (hX : IsDeligneMumford X) (hF' : IsDeligneMumford F')
    (hX' : IsDeligneMumford X') (hF'' : IsDeligneMumford F'') (hX'' : IsDeligneMumford X'')
    (i : StackInGroupoids.Hom F X) (f : StackInGroupoids.Hom X' X)
    (g : StackInGroupoids.Hom F' F) (i' : StackInGroupoids.Hom F' X')
    (f' : StackInGroupoids.Hom X'' X') (g' : StackInGroupoids.Hom F'' F')
    (i'' : StackInGroupoids.Hom F'' X'')
    (c : @Iso (F'.toSchPseudofunctor ⟶ X.toSchPseudofunctor) _ (g.vcomp i) (i'.vcomp f))
    (c' : @Iso (F''.toSchPseudofunctor ⟶ X'.toSchPseudofunctor) _ (g'.vcomp i') (i''.vcomp f'))
    : (sheafCompose (etaleTopology F''.toSchPseudofunctor) (forget CommRingCat.{u + 1})).map
        (dmConormalBaseChangeRingMap hF hX hF'' hX'' i (f'.vcomp f) (g'.vcomp g) i''
          (pasteSquareCells c c')) =
      (etaleRingedToposCompositionIso g g' hF hF' hF'').toGeometricIso.alpha.hom.app
          ((sheafCompose (etaleTopology F.toSchPseudofunctor) (forget CommRingCat.{u + 1})).obj
            (dmConormalAmbientRing i hX hF)) ≫
        (inducedEtaleRingedToposMorphism g' hF' hF'').geometric.L.map
          ((sheafCompose (etaleTopology F'.toSchPseudofunctor) (forget CommRingCat.{u + 1})).map
            (dmConormalBaseChangeRingMap hF hX hF' hX' i f g i' c)) ≫
          (sheafCompose (etaleTopology F''.toSchPseudofunctor) (forget CommRingCat.{u + 1})).map
            (dmConormalBaseChangeRingMap hF' hX' hF'' hX'' i' f' g' i'' c') := by
  have h := ringedToposChartCellPastes_baseRingMap
    (etaleRingedToposSquareIso_paste hF hX hF' hX' hF'' hX'' i f g i' f' g' i'' c c')
  rw [← dmConormalBaseChangeRingMap_eq_squareBaseRingMap,
    ← dmConormalBaseChangeRingMap_eq_squareBaseRingMap,
    ← dmConormalBaseChangeRingMap_eq_squareBaseRingMap] at h
  refine (congrArg (fun m => (sheafCompose (etaleTopology F''.toSchPseudofunctor)
    (forget CommRingCat.{u + 1})).map m) h).trans ?_
  rw [Functor.map_comp, Functor.map_comp, Functor.map_comp]
  let ψ := (sheafCompose (etaleTopology F'.toSchPseudofunctor) (forget CommRingCat.{u + 1})).map
    (dmConormalBaseChangeRingMap hF hX hF' hX' i f g i' c)
  let ψ' := (sheafCompose (etaleTopology F''.toSchPseudofunctor) (forget CommRingCat.{u + 1})).map
    (dmConormalBaseChangeRingMap hF' hX' hF'' hX'' i' f' g' i'' c')
  let A := dmConormalAmbientRing i hX hF
  let A₁ := (Sheaf.ringedInverseImage (inducedEtaleRingedToposMorphism g hF hF').geometric).obj A
  let f₁ : Sheaf.RingedToposMorphism A A₁ :=
    ⟨(inducedEtaleRingedToposMorphism g hF hF').geometric, 𝟙 _⟩
  let f₂ : Sheaf.RingedToposMorphism A₁
      ((Sheaf.ringedInverseImage (inducedEtaleRingedToposMorphism g' hF' hF'').geometric).obj A₁) :=
    ⟨(inducedEtaleRingedToposMorphism g' hF' hF'').geometric, 𝟙 _⟩
  refine congrArg (fun m => (etaleRingedToposCompositionIso g g' hF hF' hF'').toGeometricIso.alpha.hom.app
          ((sheafCompose (etaleTopology F.toSchPseudofunctor) (forget CommRingCat.{u + 1})).obj
            (dmConormalAmbientRing i hX hF)) ≫ m) ?_
  exact (congrArg (fun m => m ≫ (inducedEtaleRingedToposMorphism g' hF' hF'').geometric.L.map ψ ≫ ψ')
    (inverseImageCompositionComparison_underlying f₁ f₂)).trans
    (Category.id_comp
      ((inducedEtaleRingedToposMorphism g' hF' hF'').geometric.L.map ψ ≫ ψ'))

/-- The base ring map of the outer square at a point given by two successive points. -/
private theorem dmConormalBaseChangeRingMap_paste_sections
    {F X F' X' F'' X'' : StackInGroupoids.{u}}
    (hF : IsDeligneMumford F) (hX : IsDeligneMumford X) (hF' : IsDeligneMumford F')
    (hX' : IsDeligneMumford X') (hF'' : IsDeligneMumford F'') (hX'' : IsDeligneMumford X'')
    (i : StackInGroupoids.Hom F X) (f : StackInGroupoids.Hom X' X)
    (g : StackInGroupoids.Hom F' F) (i' : StackInGroupoids.Hom F' X')
    (f' : StackInGroupoids.Hom X'' X') (g' : StackInGroupoids.Hom F'' F')
    (i'' : StackInGroupoids.Hom F'' X'')
    (c : @Iso (F'.toSchPseudofunctor ⟶ X.toSchPseudofunctor) _ (g.vcomp i) (i'.vcomp f))
    (c' : @Iso (F''.toSchPseudofunctor ⟶ X'.toSchPseudofunctor) _ (g'.vcomp i') (i''.vcomp f'))
    {V : AlgebraicSpaceEtaleObject F.toSchPseudofunctor}
    {V' : AlgebraicSpaceEtaleObject F'.toSchPseudofunctor}
    {U : AlgebraicSpaceEtaleObject F''.toSchPseudofunctor}
    (a₁ : ((inducedEtaleRingedToposMorphism g hF hF').geometric.L.obj
      ((presheafToSheaf (etaleTopology F.toSchPseudofunctor) (Type (u + 1))).obj
        (yoneda.obj V))).obj.obj (op V'))
    (a' : ((inducedEtaleRingedToposMorphism g' hF' hF'').geometric.L.obj
      ((presheafToSheaf (etaleTopology F'.toSchPseudofunctor) (Type (u + 1))).obj
        (yoneda.obj V'))).obj.obj (op U))
    (b : ((inducedEtaleRingedToposMorphism (g'.vcomp g) hF hF'').geometric.L.obj
      ((presheafToSheaf (etaleTopology F.toSchPseudofunctor) (Type (u + 1))).obj
        (yoneda.obj V))).obj.obj (op U))
    (H : ((etaleRingedToposCompositionIso g g' hF hF' hF'').toGeometricIso.alpha.hom.app
        ((presheafToSheaf (etaleTopology F.toSchPseudofunctor) (Type (u + 1))).obj
          (yoneda.obj V))).hom.app (op U) b =
      ((inducedEtaleRingedToposMorphism g' hF' hF'').geometric.L.map
        (SecMap (etaleTopology F'.toSchPseudofunctor) V'
          ((inducedEtaleRingedToposMorphism g hF hF').geometric.L.obj
            ((presheafToSheaf (etaleTopology F.toSchPseudofunctor) (Type (u + 1))).obj
              (yoneda.obj V))) a₁)).hom.app (op U) a')
    (z : (dmConormalAmbientRing i hX hF).obj.obj (op V)) :
    cotangentPulledBackRingSections
        (inducedEtaleRingedToposMorphism (g'.vcomp g) hF hF'').geometric
        (dmConormalBaseChangeRingMap hF hX hF'' hX'' i (f'.vcomp f) (g'.vcomp g) i''
          (pasteSquareCells c c')) b z =
      cotangentPulledBackRingSections (inducedEtaleRingedToposMorphism g' hF' hF'').geometric
        (dmConormalBaseChangeRingMap hF' hX' hF'' hX'' i' f' g' i'' c') a'
        (cotangentPulledBackRingSections (inducedEtaleRingedToposMorphism g hF hF').geometric
          (dmConormalBaseChangeRingMap hF hX hF' hX' i f g i' c) a₁ z) :=
  pulledBackRingSections_comp_iso (inducedEtaleRingedToposMorphism g hF hF').geometric
    (inducedEtaleRingedToposMorphism g' hF' hF'').geometric
    (inducedEtaleRingedToposMorphism (g'.vcomp g) hF hF'').geometric
    (etaleRingedToposCompositionIso g g' hF hF' hF'').toGeometricIso
    (dmConormalBaseChangeRingMap hF hX hF' hX' i f g i' c)
    (dmConormalBaseChangeRingMap hF' hX' hF'' hX'' i' f' g' i'' c')
    (dmConormalBaseChangeRingMap hF hX hF'' hX'' i (f'.vcomp f) (g'.vcomp g) i''
      (pasteSquareCells c c'))
    (dmConormalBaseChangeRingMap_paste_forget hF hX hF' hX' hF'' hX'' i f g i' f' g' i'' c c')
    a₁ a' b H z

/-- The composite of two maps out of module pullbacks at a point given by two successive points. -/
private theorem dmModulePullbackComp_evaluate {F F' F'' : StackInGroupoids.{u}}
    (hF : IsDeligneMumford F) (hF' : IsDeligneMumford F') (hF'' : IsDeligneMumford F'')
    (g : StackInGroupoids.Hom F' F) (g' : StackInGroupoids.Hom F'' F')
    {M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing F.toSchPseudofunctor))}
    {M' : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing F'.toSchPseudofunctor))}
    {N : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing F''.toSchPseudofunctor))}
    (θ : (dmModulePullback g hF hF').obj M ⟶ M') (θ' : (dmModulePullback g' hF' hF'').obj M' ⟶ N)
    {V : AlgebraicSpaceEtaleObject F.toSchPseudofunctor}
    {V' : AlgebraicSpaceEtaleObject F'.toSchPseudofunctor}
    {U : AlgebraicSpaceEtaleObject F''.toSchPseudofunctor}
    (a₁ : ((inducedEtaleRingedToposMorphism g hF hF').geometric.L.obj
      ((presheafToSheaf (etaleTopology F.toSchPseudofunctor) (Type (u + 1))).obj
        (yoneda.obj V))).obj.obj (op V'))
    (a' : ((inducedEtaleRingedToposMorphism g' hF' hF'').geometric.L.obj
      ((presheafToSheaf (etaleTopology F'.toSchPseudofunctor) (Type (u + 1))).obj
        (yoneda.obj V'))).obj.obj (op U))
    (b : ((inducedEtaleRingedToposMorphism (g'.vcomp g) hF hF'').geometric.L.obj
      ((presheafToSheaf (etaleTopology F.toSchPseudofunctor) (Type (u + 1))).obj
        (yoneda.obj V))).obj.obj (op U))
    (H : ((etaleRingedToposCompositionIso g g' hF hF' hF'').toGeometricIso.alpha.hom.app
        ((presheafToSheaf (etaleTopology F.toSchPseudofunctor) (Type (u + 1))).obj
          (yoneda.obj V))).hom.app (op U) b =
      ((inducedEtaleRingedToposMorphism g' hF' hF'').geometric.L.map
        (SecMap (etaleTopology F'.toSchPseudofunctor) V'
          ((inducedEtaleRingedToposMorphism g hF hF').geometric.L.obj
            ((presheafToSheaf (etaleTopology F.toSchPseudofunctor) (Type (u + 1))).obj
              (yoneda.obj V))) a₁)).hom.app (op U) a')
    (m : M.val.obj (op V)) :
    dmEvaluateDirectImage (g'.vcomp g) hF hF'' N b
        (((dmModulePullbackAdj (g'.vcomp g) hF hF'').homEquiv _ _
          ((dmModulePullbackComp g' g hF'' hF' hF).inv.app M ≫
            (dmModulePullback g' hF' hF'').map θ ≫ θ')).val.app (op V) m) =
      dmEvaluateDirectImage g' hF' hF'' N a'
        (((dmModulePullbackAdj g' hF' hF'').homEquiv _ _ θ').val.app (op V')
          (dmEvaluateDirectImage g hF hF' M' a₁
            (((dmModulePullbackAdj g hF hF').homEquiv _ _ θ).val.app (op V) m))) := by
  rw [dmEvaluateDirectImage_def, dmEvaluateDirectImage_def, dmEvaluateDirectImage_def]
  exact modulePullback_evaluation_comp (inducedEtaleRingedToposMorphism g hF hF')
    (inducedEtaleRingedToposMorphism g' hF' hF'')
    (inducedEtaleRingedToposMorphism (g'.vcomp g) hF hF'')
    (etaleRingedToposCompositionIso g g' hF hF' hF'').toGeometricIso
    (dmModulePullbackAdj g hF hF') (dmModulePullbackAdj g' hF' hF'')
    (dmModulePullbackAdj (g'.vcomp g) hF hF'') (dmModulePullbackComp g' g hF'' hF' hF)
    θ θ' (toSheaf_dmModulePullbackComp_conjugate g' g hF'' hF' hF _) a₁ a' b H m

/-- The composite of two conormal base changes sends classes to classes, at a point given by two
successive points. -/
private theorem dmConormalBaseChange_comp_on_classes_of_points
    {F X F' X' F'' X'' : StackInGroupoids.{u}}
    (hF : IsDeligneMumford F) (hX : IsDeligneMumford X) (hF' : IsDeligneMumford F')
    (hX' : IsDeligneMumford X') (hF'' : IsDeligneMumford F'') (hX'' : IsDeligneMumford X'')
    (i : StackInGroupoids.Hom F X) (f : StackInGroupoids.Hom X' X)
    (g : StackInGroupoids.Hom F' F) (i' : StackInGroupoids.Hom F' X')
    (f' : StackInGroupoids.Hom X'' X') (g' : StackInGroupoids.Hom F'' F')
    (i'' : StackInGroupoids.Hom F'' X'')
    (c : @Iso (F'.toSchPseudofunctor ⟶ X.toSchPseudofunctor) _ (g.vcomp i) (i'.vcomp f))
    (c' : @Iso (F''.toSchPseudofunctor ⟶ X'.toSchPseudofunctor) _ (g'.vcomp i') (i''.vcomp f'))
    {V : AlgebraicSpaceEtaleObject F.toSchPseudofunctor}
    {V' : AlgebraicSpaceEtaleObject F'.toSchPseudofunctor}
    {U : AlgebraicSpaceEtaleObject F''.toSchPseudofunctor}
    (a₁ : ((inducedEtaleRingedToposMorphism g hF hF').geometric.L.obj
      ((presheafToSheaf (etaleTopology F.toSchPseudofunctor) (Type (u + 1))).obj
        (yoneda.obj V))).obj.obj (op V'))
    (a' : ((inducedEtaleRingedToposMorphism g' hF' hF'').geometric.L.obj
      ((presheafToSheaf (etaleTopology F'.toSchPseudofunctor) (Type (u + 1))).obj
        (yoneda.obj V'))).obj.obj (op U))
    (b : ((inducedEtaleRingedToposMorphism (g'.vcomp g) hF hF'').geometric.L.obj
      ((presheafToSheaf (etaleTopology F.toSchPseudofunctor) (Type (u + 1))).obj
        (yoneda.obj V))).obj.obj (op U))
    (H : ((etaleRingedToposCompositionIso g g' hF hF' hF'').toGeometricIso.alpha.hom.app
        ((presheafToSheaf (etaleTopology F.toSchPseudofunctor) (Type (u + 1))).obj
          (yoneda.obj V))).hom.app (op U) b =
      ((inducedEtaleRingedToposMorphism g' hF' hF'').geometric.L.map
        (SecMap (etaleTopology F'.toSchPseudofunctor) V'
          ((inducedEtaleRingedToposMorphism g hF hF').geometric.L.obj
            ((presheafToSheaf (etaleTopology F.toSchPseudofunctor) (Type (u + 1))).obj
              (yoneda.obj V))) a₁)).hom.app (op U) a')
    (x : (cotangentKernelInSourceRing.{u + 1}
      (inducedEtaleRingedToposMorphism i hX hF).structureMap).val.obj (op V))
    (x'' : (cotangentKernelInSourceRing.{u + 1}
      (inducedEtaleRingedToposMorphism i'' hX'' hF'').structureMap).val.obj (op U))
    (hx'' : dmConormalKernelInclusion i'' hX'' hF'' U x'' =
      cotangentPulledBackRingSections
        (inducedEtaleRingedToposMorphism (g'.vcomp g) hF hF'').geometric
        (dmConormalBaseChangeRingMap hF hX hF'' hX'' i (f'.vcomp f) (g'.vcomp g) i''
          (pasteSquareCells c c')) b (dmConormalKernelInclusion i hX hF V x)) :
    dmEvaluateDirectImage (g'.vcomp g) hF hF'' _ b
        (((dmModulePullbackAdj (g'.vcomp g) hF hF'').homEquiv _ _
          ((dmModulePullbackComp g' g hF'' hF' hF).inv.app (dmConormalModule i hX hF) ≫
            (dmModulePullback g' hF' hF'').map (dmConormalBaseChange hF hX hF' hX' i f g i' c) ≫
            dmConormalBaseChange hF' hX' hF'' hX'' i' f' g' i'' c')).val.app (op V)
          (dmConormalClass i hX hF V x)) =
      dmConormalClass i'' hX'' hF'' U x'' := by
  obtain ⟨x', hx'⟩ := exists_dmConormalKernelInclusion_baseChange hF hX hF' hX' i f g i' c a₁ x
  have h₁ := (dmConormalBaseChange_spec hF hX hF' hX' i f g i' c).app_dmConormalClass
    V V' a₁ x x' hx'
  have h₂ := (dmConormalBaseChange_spec hF' hX' hF'' hX'' i' f' g' i'' c').app_dmConormalClass
    V' U a' x' x'' ((hx''.trans (dmConormalBaseChangeRingMap_paste_sections hF hX hF' hX' hF'' hX''
      i f g i' f' g' i'' c c' a₁ a' b H _)).trans (congrArg _ hx'.symm))
  refine (dmModulePullbackComp_evaluate hF hF' hF'' g g' _ _ a₁ a' b H _).trans ?_
  rw [h₁]
  exact h₂

/-- The composite of two conormal base changes sends the class of `x` at a point `a` to the class of
the image of `x` under the base ring map of the outer square. -/
private theorem dmConormalBaseChange_comp_on_classes
    {F X F' X' F'' X'' : StackInGroupoids.{u}}
    (hF : IsDeligneMumford F) (hX : IsDeligneMumford X) (hF' : IsDeligneMumford F')
    (hX' : IsDeligneMumford X') (hF'' : IsDeligneMumford F'') (hX'' : IsDeligneMumford X'')
    (i : StackInGroupoids.Hom F X) (f : StackInGroupoids.Hom X' X)
    (g : StackInGroupoids.Hom F' F) (i' : StackInGroupoids.Hom F' X')
    (f' : StackInGroupoids.Hom X'' X') (g' : StackInGroupoids.Hom F'' F')
    (i'' : StackInGroupoids.Hom F'' X'')
    (c : @Iso (F'.toSchPseudofunctor ⟶ X.toSchPseudofunctor) _ (g.vcomp i) (i'.vcomp f))
    (c' : @Iso (F''.toSchPseudofunctor ⟶ X'.toSchPseudofunctor) _ (g'.vcomp i') (i''.vcomp f'))
    {V : AlgebraicSpaceEtaleObject F.toSchPseudofunctor}
    {V'' : AlgebraicSpaceEtaleObject F''.toSchPseudofunctor}
    (a : ((inducedEtaleRingedToposMorphism (g'.vcomp g) hF hF'').geometric.L.obj
      ((presheafToSheaf (etaleTopology F.toSchPseudofunctor) (Type (u + 1))).obj
        (yoneda.obj V))).obj.obj (op V''))
    (x : (cotangentKernelInSourceRing.{u + 1}
      (inducedEtaleRingedToposMorphism i hX hF).structureMap).val.obj (op V))
    (x'' : (cotangentKernelInSourceRing.{u + 1}
      (inducedEtaleRingedToposMorphism i'' hX'' hF'').structureMap).val.obj (op V''))
    (hx'' : dmConormalKernelInclusion i'' hX'' hF'' V'' x'' =
      cotangentPulledBackRingSections
        (inducedEtaleRingedToposMorphism (g'.vcomp g) hF hF'').geometric
        (dmConormalBaseChangeRingMap hF hX hF'' hX'' i (f'.vcomp f) (g'.vcomp g) i''
          (pasteSquareCells c c')) a (dmConormalKernelInclusion i hX hF V x)) :
    dmEvaluateDirectImage (g'.vcomp g) hF hF'' _ a
        (((dmModulePullbackAdj (g'.vcomp g) hF hF'').homEquiv _ _
          ((dmModulePullbackComp g' g hF'' hF' hF).inv.app (dmConormalModule i hX hF) ≫
            (dmModulePullback g' hF' hF'').map (dmConormalBaseChange hF hX hF' hX' i f g i' c) ≫
            dmConormalBaseChange hF' hX' hF'' hX'' i' f' g' i'' c')).val.app (op V)
          (dmConormalClass i hX hF V x)) =
      dmConormalClass i'' hX'' hF'' V'' x'' := by
  let rg := inducedEtaleRingedToposMorphism g hF hF'
  let rg' := inducedEtaleRingedToposMorphism g' hF' hF''
  let rk := inducedEtaleRingedToposMorphism (g'.vcomp g) hF hF''
  let e := etaleRingedToposCompositionIso g g' hF hF' hF''
  let Q := (presheafToSheaf (etaleTopology F.toSchPseudofunctor) (Type (u + 1))).obj (yoneda.obj V)
  let NT := (SheafOfModules.toSheaf _ ⋙
    sheafCompose (etaleTopology F''.toSchPseudofunctor) (forget AddCommGrpCat.{u + 1})).obj
      (dmConormalModule i'' hX'' hF'')
  have hsep := ((isSheaf_iff_isSheaf_of_type (etaleTopology F''.toSchPseudofunctor) NT.obj).mp
    NT.property _ (inverseImage_section_locally_pulledBack rg'.geometric (rg.geometric.L.obj Q)
      V'' ((e.toGeometricIso.alpha.hom.app Q).hom.app (op V'') a))).isSeparatedFor
  refine hsep.ext fun U v hv => ?_
  obtain ⟨V', a', a₁, ha⟩ := hv
  have hpt : (e.toGeometricIso.alpha.hom.app Q).hom.app (op U) ((rk.geometric.L.obj Q).obj.map v.op a) =
      (rg'.geometric.L.map (SecMap (etaleTopology F'.toSchPseudofunctor) V'
        (rg.geometric.L.obj Q) a₁)).hom.app (op U) a' :=
    (NatTrans.naturality_apply (e.toGeometricIso.alpha.hom.app Q).hom v.op a).trans
      (ha.trans (evaluateDirectImageSection_unit rg'.geometric a' a₁))
  have key := dmConormalBaseChange_comp_on_classes_of_points hF hX hF' hX' hF'' hX'' i f g i' f' g'
    i'' c c' a₁ a' _ hpt x
    ((cotangentKernelInSourceRing.{u + 1}
      (inducedEtaleRingedToposMorphism i'' hX'' hF'').structureMap).val.map v.op x'')
    (((dmConormalKernelInclusion_restrict hF'' hX'' i'' v x'').trans (congrArg _ hx'')).trans
      (cotangentPulledBackRingSections_restrict_point rk.geometric _ v a _))
  rw [dmEvaluateDirectImage_def] at key ⊢
  exact ((evaluateDirectImageSection_point_map rk.geometric NT v a _).symm.trans key).trans
    (dmConormalClass_restrict hF'' hX'' i'' v x'').symm

/-- Pasting law for the conormal base change of two adjacent squares. -/
theorem dmConormalBaseChange_comp
    {F X F' X' F'' X'' : StackInGroupoids.{u}}
    (hF : IsDeligneMumford F) (hX : IsDeligneMumford X) (hF' : IsDeligneMumford F')
    (hX' : IsDeligneMumford X') (hF'' : IsDeligneMumford F'') (hX'' : IsDeligneMumford X'')
    (i : StackInGroupoids.Hom F X) (f : StackInGroupoids.Hom X' X)
    (g : StackInGroupoids.Hom F' F) (i' : StackInGroupoids.Hom F' X')
    (f' : StackInGroupoids.Hom X'' X') (g' : StackInGroupoids.Hom F'' F')
    (i'' : StackInGroupoids.Hom F'' X'')
    (c : @Iso (F'.toSchPseudofunctor ⟶ X.toSchPseudofunctor) _ (g.vcomp i) (i'.vcomp f))
    (c' : @Iso (F''.toSchPseudofunctor ⟶ X'.toSchPseudofunctor) _ (g'.vcomp i') (i''.vcomp f'))
    : (dmModulePullbackComp g' g hF'' hF' hF).inv.app (dmConormalModule i hX hF) ≫
        (dmModulePullback g' hF' hF'').map (dmConormalBaseChange hF hX hF' hX' i f g i' c) ≫
        dmConormalBaseChange hF' hX' hF'' hX'' i' f' g' i'' c' =
      dmConormalBaseChange hF hX hF'' hX'' i (f'.vcomp f) (g'.vcomp g) i''
        (pasteSquareCells c c') := by
  refine (existsUnique_isDmConormalBaseChange hF hX hF'' hX'' i (f'.vcomp f) (g'.vcomp g) i''
    (pasteSquareCells c c')).unique ?_
    (dmConormalBaseChange_spec hF hX hF'' hX'' i (f'.vcomp f) (g'.vcomp g) i''
      (pasteSquareCells c c'))
  refine isDmConormalBaseChange_of_app_dmConormalClass ?_
  intro V V'' a x x'' hx''
  exact dmConormalBaseChange_comp_on_classes hF hX hF' hX' hF'' hX'' i f g i' f' g' i'' c c'
    a x x'' hx''

end HodgeAtoms
