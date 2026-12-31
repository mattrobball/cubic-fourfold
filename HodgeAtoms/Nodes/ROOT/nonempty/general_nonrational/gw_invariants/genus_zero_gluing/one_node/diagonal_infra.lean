module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.coincidence_triangle
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
public import Mathlib.Algebra.Category.Grp.Zero
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocallyFree
import HodgeAtoms.Nodes.Concepts.etale_module_pullback_has_rank
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_open_restriction_cone_witness.geometry
import HodgeAtoms.Nodes.«def».chow.virtual_localization.truncated_equivariant_obstruction_theory.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.truncated_equivariant_obstruction_theory
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.linearization_public.dmBaseDifferentials
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.target_rank
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_over_c_independence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.atlas_str_vcomp
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.etale_atlas_dimension
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.qcqs_algebraic_space_agreement
import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_regular_dm
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import StacksFrontier.AlgebraicGeometry.Picard.SmoothCurveLocalDimension
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces DerivedCategory
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory

local notation "Mod[" X "]" => DifferentialStackModules X
local notation "SDM" T:max => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
set_option quotPrecheck false
local notation "deg(" X "," n ")" => singleFunctor (DifferentialStackModules X) n

/-- If the stack of a scheme `Y` over `Spec K` is a smooth algebraic stack of dimension
`c`, then `Y → Spec K` is smooth of relative dimension `c`. -/
theorem smoothOfRelativeDimension_of_smooth_schemeOverStack {K : Type} [Field K]
    {Y : Over (Spec (CommRingCat.of K))} {c : ℕ}
    (smooth : SmoothAlgebraicStackOfDimension (schemeOverStack Y) c) :
    SmoothOfRelativeDimension c Y.hom := by
  let idMap : (schemeStack Y.left).toSchPseudofunctor.StrongTrans
      (schemeStack Y.left).toSchPseudofunctor :=
    Pseudofunctor.StrongTrans.id _
  have hIdHom : homOfStrongTrans idMap = 𝟙 (yoneda.obj Y.left) := by
    ext b y
    rfl
  have hGpd : IsGroupoidValued (schemeStack Y.left).toSchPseudofunctor := fun _ => inferInstance
  have hRep (P : MorphismProperty Scheme.{0}) (hId : ∀ W : Scheme.{0}, P (𝟙 W)) :
      IsRepresentableWith (HoldsViaSome P) idMap := by
    refine ⟨hGpd, hGpd, fun T t => ?_⟩
    let g : T ⟶ Y.left := yoneda.preimage (homOfStrongTrans t)
    have hg : yoneda.map g = homOfStrongTrans t := yoneda.map_preimage _
    have hp : IsPullback (yoneda.map g) (𝟙 (yoneda.obj T))
        (homOfStrongTrans idMap) (homOfStrongTrans t) := by
      rw [hIdHom, hg.symm]
      exact IsPullback.of_id_snd (f := yoneda.map g)
    obtain ⟨R, he, hto⟩ := exists_spaceRep_toBase_eq
      (X := AlgSpace.ofScheme.obj Y.left) (Y := AlgSpace.ofScheme.obj Y.left)
      (m := idMap) (t := t) (IsAlgebraicSpace.yoneda_obj T) hp
    let e : yoneda.obj T ≅ R.space := (eqToIso he).symm
    let π : EtalePresentation R.space :=
      ⟨T, e.hom, (EtaleAtlas.of_isIso (𝟙 (yoneda.obj T))).comp_iso e⟩
    refine ⟨R, π, ?_⟩
    have hπ : π.a ≫ R.toBase = yoneda.map (𝟙 T) := by
      rw [hto, yoneda.map_id]
      simp [π, e]
    have hpre : yoneda.preimage (π.a ≫ R.toBase) = 𝟙 T :=
      (congrArg yoneda.preimage hπ).trans (yoneda.preimage_map (𝟙 T))
    exact hpre.symm ▸ hId T
  have hSmoothId : MorphismProperty.ContainsIdentities @Smooth :=
    HasRingHomProperty.containsIdentities (P := @Smooth) (fun R _ => RingHom.Smooth.id R)
  let Aid : SmoothAtlas (schemeStack Y.left).toSchPseudofunctor :=
    ⟨Y.left, idMap, hRep @Smooth (fun W => hSmoothId.id_mem W),
      hRep @Surjective (fun W => (inferInstance :
        MorphismProperty.ContainsIdentities @Surjective).id_mem W)⟩
  have hstr : (schemeOverStack Y).atlasStr Aid = Y.hom := by
    have hobj : (idMap.app (.mk (op Y.left))).toFunctor.obj
        (show ULift.{1} (Discrete (Y.left ⟶ Y.left)) from ⟨⟨𝟙 Y.left⟩⟩) =
        (show ULift.{1} (Discrete (Y.left ⟶ Y.left)) from ⟨⟨𝟙 Y.left⟩⟩) := rfl
    have hmap : homOfStrongTrans (schemeStackMap Y.hom) = yoneda.map Y.hom := by
      ext b y
      rfl
    change pt (yoneda.obj (Spec (CommRingCat.of K)))
      (((schemeStackMap Y.hom).app (.mk (op Y.left))).toFunctor.obj
        (show ULift.{1} (Discrete (Y.left ⟶ Y.left)) from ⟨⟨𝟙 Y.left⟩⟩)) = Y.hom
    have heval : pt (yoneda.obj (Spec (CommRingCat.of K)))
        (((schemeStackMap Y.hom).app (.mk (op Y.left))).toFunctor.obj
          (show ULift.{1} (Discrete (Y.left ⟶ Y.left)) from ⟨⟨𝟙 Y.left⟩⟩)) =
        (homOfStrongTrans (schemeStackMap Y.hom)).app (op Y.left) (𝟙 Y.left) := rfl
    rw [heval, hmap]
    rfl
  have hsm : Smooth Y.hom := by
    have h : Smooth ((schemeOverStack Y).atlasStr Aid) :=
      (isSmoothOver_iff_forall_atlas (schemeOverStack Y) smooth.1).1 smooth.2.1 Aid
    rwa [hstr] at h
  haveI : Smooth Y.hom := hsm
  have ha_et : IsRepresentableWith (HoldsViaSome @Etale) Aid.map :=
    hRep @Etale (fun W => (inferInstance :
      MorphismProperty.ContainsIdentities @Etale).id_mem W)
  have ha_surj : IsRepresentableWith (HoldsViaSome @Surjective) Aid.map :=
    hRep @Surjective (fun W => (inferInstance :
      MorphismProperty.ContainsIdentities @Surjective).id_mem W)
  rw [TauCeti.AlgebraicGeometry.smoothOfRelativeDimension_iff_ringKrullDim_stalk_eq]
  refine ⟨hsm, fun x hx => ?_⟩
  obtain ⟨K', instK, instKalg, ι, hι⟩ := HodgeAtoms.exists_geometric_lift x
  letI := instK
  letI := instKalg
  have hcomm : Aid.map.vcomp (schemeOverStack Y).toBase = schemeStackMap Y.hom :=
    (@vcomp_eq_schemeStackMap_atlasStr _ (schemeOverStack Y) Aid).trans
      (congrArg schemeStackMap hstr)
  let ξ : GeometricPoint (schemeOverStack Y).X :=
    { K := K'
      point := HodgeAtoms.Stack.ofPresheafHom (yoneda.map ι) ≫ Aid.map }
  let φx : (Aid.map.app (.mk (op (Spec (CommRingCat.of K'))))).toFunctor.obj
        ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj Y.left)
          (op (Spec (CommRingCat.of K')))).symm ι) ≅
      (ξ.point.app (.mk (op (Spec (CommRingCat.of K'))))).toFunctor.obj
        ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj (Spec (CommRingCat.of K')))
          (op (Spec (CommRingCat.of K')))).symm (𝟙 _)) :=
    eqToIso (congrArg ((Aid.map.app (.mk (op (Spec (CommRingCat.of K'))))).toFunctor.obj)
      (ULift.ext (Discrete.ext (Category.id_comp ι).symm)))
  let p : StackOver.Hom ⟨schemeStack Y.left, schemeStackMap Y.hom⟩ (schemeOverStack Y) :=
    Over.homMk Aid.map hcomm
  have hlft : LocallyOfFiniteType (Over.mk Y.hom).hom :=
    inferInstanceAs (LocallyOfFiniteType Y.hom)
  obtain ⟨m, hm, hme⟩ := topologicalKrullDimAt_eq_of_hasDimensionAt_etale_atlas
    (schemeOverStack Y) smooth.1 (Over.mk Y.hom) p hlft ha_et ha_surj ξ (smooth.2.2 ξ) ι φx
  have hm' : Stacks.topologicalKrullDimAt Y.left (ι.base (IsLocalRing.closedPoint K')) =
      ((m : ℕ∞) : WithBot ℕ∞) := hm
  rw [hι] at hm'
  have hmn : m = c := by exact_mod_cast hme.symm
  rw [← Stacks.AlgebraicGeometry.topologicalKrullDimAt_eq_ringKrullDim_stalk_of_closed_point
    Y.hom x hx, hm', hmn]
  rfl

/-- **Rank of a pulled-back cotangent bundle.** If `Y` is smooth of dimension `c` over `Spec K`,
`Ω` is a finite locally free sheaf on `Y` identified with the cotangent complex of `Y → Spec K`,
and `t : W → Y` is a morphism from a Deligne–Mumford stack, then the pullback `t^*Ω` has
constant étale rank `c`. -/
theorem diagonal_rankPullback {K : Type} [Field K]
    {W : StackOver (Spec (CommRingCat.of K))} {Y : Over (Spec (CommRingCat.of K))}
    {c : ℕ}
    (hW : IsSeparatedDMFiniteType W)
    (hS : IsAlgebraicStack (schemeStack (Spec (CommRingCat.of K))))
    (smooth : SmoothAlgebraicStackOfDimension (schemeOverStack Y) c)
    (A : RelativeDmCotangentPresentation (schemeStackMap Y.hom))
    (Ω : Mod[schemeStack Y.left])
    (hΩ : SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing (schemeStack Y.left).toSchPseudofunctor)) Ω)
    (φ : (deg(schemeStack Y.left,0)).obj Ω ≅ A.cotangentObject (SDM Y.left) hS)
    (t : StackInGroupoids.Hom W.X (schemeStack Y.left)) :
    EtaleModuleHasRank
      ((SheafOfModules.restrictScalars (structureSheafComparison W.X).inv).obj
        (dmModulePullbackObj (SDM Y.left) hW.1 t Ω)) c := by
  haveI : SmoothOfRelativeDimension c Y.hom :=
    smoothOfRelativeDimension_of_smooth_schemeOverStack smooth
  let H := DerivedCategory.homologyFunctor (DifferentialStackModules (schemeStack Y.left)) 0
  have hC : IsIso (H.map (dmCotangentToDifferentials (X := schemeOverStack Y) (SDM Y.left) A)) :=
    isIso_homologyFunctor_zero_dmCotangentToDifferentials (X := schemeOverStack Y) (SDM Y.left) A
  let eΩ : Ω ≅ dmBaseDifferentials (SDM Y.left) (schemeOverStack Y).toBase :=
    ((DerivedCategory.singleFunctorCompHomologyFunctorIso
        (DifferentialStackModules (schemeStack Y.left)) 0).app Ω).symm ≪≫
      H.mapIso φ ≪≫ @asIso _ _ _ _ _ hC ≪≫
      (DerivedCategory.singleFunctorCompHomologyFunctorIso
        (DifferentialStackModules (schemeStack Y.left)) 0).app
        (dmBaseDifferentials (SDM Y.left) (schemeOverStack Y).toBase)
  have hrankBase : EtaleModuleHasRank
      ((SheafOfModules.restrictScalars (structureSheafComparison (schemeStack Y.left)).inv).obj
        (dmBaseDifferentials (SDM Y.left) (schemeStackMap Y.hom))) c :=
    bigJFixed_target_rank Y.hom c (SDM Y.left) (schemeStack_isDeligneMumford _)
  have hrankΩ : EtaleModuleHasRank
      ((SheafOfModules.restrictScalars (structureSheafComparison (schemeStack Y.left)).inv).obj
        Ω) c :=
    etaleModuleHasRank_of_iso
      ((SheafOfModules.restrictScalars (structureSheafComparison (schemeStack Y.left)).inv).mapIso
        eΩ.symm) hrankBase
  exact etaleModuleHasRank_modulePullback (SDM Y.left) hW.1 t Ω c hrankΩ

end HodgeAtoms.Stack
