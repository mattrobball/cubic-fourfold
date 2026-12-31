module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.bihomogeneous_hilbert_scheme
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.bihomogeneous_hilbert_representable
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.bihomogeneous_hilbert_representable.ample_opens
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.bihomogeneous_hilbert_representable.opens
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.bihomogeneous_hilbert_scheme_finite_type.restricted_representable
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.bihomogeneous_hilbert_scheme_finite_type.map_comap_of_isIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.bihomogeneous_hilbert_scheme_finite_type.projective_over_base
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.bihomogeneous_hilbert_representable.graph
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.bihomogeneous_hilbert_representable.numerics
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.bihomogeneous_hilbert_representable.polynomial
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.bihomogeneous_hilbert_representable.universal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.bihomogeneous_hilbert_representable.membership
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.bihomogeneous_hilbert_representable.euler
public import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic
public import Hironaka.Scheme.ProjectiveBundle.Proper
public import Mathlib.RingTheory.HopkinsLevitzki
public import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.DivisorFirstDifference
public import StacksFrontier.AlgebraicGeometry.Quot.ProjectiveQuot.FibreHilbert
import StacksFrontier.AlgebraicGeometry.Quot.ProjectiveQuotClosedSubschemeBaseChange
import StacksFrontier.AlgebraicGeometry.Flatness.FlatteningFunctor.WeilRestriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_condition_base_change
import StacksFrontier.AlgebraicGeometry.Quot.C1590Private.FibreHilbertLocus

public section
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits Opposite
open CategoryTheory.MonoidalCategory
open Stacks.AlgebraicGeometry Stacks.AlgebraicGeometry.ProjectiveQuot
open Stacks.AlgebraicGeometry.ProperFlatFibreEulerCharacteristic
open TauCeti.AlgebraicGeometry

universe u

namespace HodgeAtoms.BihomogeneousHilbert

/-- The sheaf of ideals of the member of `Quot` read off a finitely presented closed immersion
is the kernel of the closed immersion. -/
theorem idealSheafDataOfFamily_familyOfClosedImmersion' {n : ℕ} {T Z : Scheme.{u}}
    (j : Z ⟶ projectiveSpaceOver n T) [IsClosedImmersion j]
    (hfp : (quotient (familyOfClosedImmersion j)).IsFinitePresentation) :
    idealSheafDataOfFamily (familyOfClosedImmersion j) hfp = j.ker := by
  refine Stacks.IdealSheaf.eq_of_pushforwardUnit_iso ?_
  have hj : j.toImage ≫ j.imageι = j := j.toImage_imageι
  exact pushforwardUnitSubschemeOfFamilyIso (familyOfClosedImmersion j) hfp ≪≫
    quotientFamilyOfClosedImmersionIso j ≪≫
    (Scheme.Modules.pushforwardCongr hj.symm).app _ ≪≫
    ((Scheme.Modules.pushforwardComp j.toImage j.imageι).app _).symm ≪≫
    (Scheme.Modules.pushforward j.imageι).mapIso
      (HodgeAtoms.pushforwardUnitIsoOfIso (asIso j.toImage))

/-- A member of `Quot_{𝒪/ℙⁿ/ℤ}` is determined by its sheaf of ideals. -/
theorem eq_of_idealSheafDataOfFamily_eq' {n : ℕ} {T : Scheme.{u}}
    (K K' : Subobject (freeModule n 1 T)) (hK : (quotient K).IsFinitePresentation)
    (hK' : (quotient K').IsFinitePresentation)
    (h : idealSheafDataOfFamily K hK = idealSheafDataOfFamily K' hK') : K = K' := by
  have h1 := @Stacks.Divisors.submodule_eq_ker_structureSheafProjection _ (idealOfFamily K)
    (isQuasicoherent_idealOfFamily K hK)
  have h2 := @Stacks.Divisors.submodule_eq_ker_structureSheafProjection _ (idealOfFamily K')
    (isQuasicoherent_idealOfFamily K' hK')
  have h3 : idealOfFamily K = idealOfFamily K' := by
    refine h1.trans (Eq.trans ?_ h2.symm)
    exact congrArg (fun I : (projectiveSpaceOver n T).IdealSheafData =>
      Stacks.SheafOfModules.Submodule.ker (Stacks.ClosedSubscheme.structureSheafProjection I)) h
  have h5 : unitSubobject K = unitSubobject K' := by
    rw [← Scheme.Modules.submoduleSubobject_subobjectSubmodule (unitSubobject K),
      ← Scheme.Modules.submoduleSubobject_subobjectSubmodule (unitSubobject K')]
    exact congrArg Scheme.Modules.submoduleSubobject h3
  refine Subobject.map_obj_injective (freeModuleOneIso n T).hom ?_
  have h6 : ∀ S : Subobject (freeModule n 1 T),
      (Subobject.map (freeModuleOneIso n T).hom).obj S = unitSubobject S := by
    intro S
    conv_lhs => rw [← Subobject.mk_arrow S]
    exact Subobject.map_mk _ _
  rw [h6, h6, h5]

/-- The member of `Quot` cut out by the sheaf of ideals of a member is that member. -/
theorem familyOfClosedImmersion_subschemeOfFamily' {n : ℕ} {T : Scheme.{u}}
    (K : Subobject (freeModule n 1 T)) (hK : (quotient K).IsFinitePresentation) :
    familyOfClosedImmersion (subschemeOfFamilyι K hK) = K := by
  have h' : (quotient (familyOfClosedImmersion (subschemeOfFamilyι K hK))).IsFinitePresentation :=
    Stacks.SheafOfModules.IsFinitePresentation.of_iso hK
      (pushforwardUnitSubschemeOfFamilyIso K hK).symm |>
      fun h => Stacks.SheafOfModules.IsFinitePresentation.of_iso h
        (quotientFamilyOfClosedImmersionIso (subschemeOfFamilyι K hK)).symm
  refine eq_of_idealSheafDataOfFamily_eq' _ _ h' hK ?_
  rw [idealSheafDataOfFamily_familyOfClosedImmersion']
  exact Scheme.IdealSheafData.ker_subschemeι _

/-- A closed subscheme of `ℙⁿ_T` which is flat and locally of finite presentation over `T` is a
member of `Quot_{𝒪^{⊕ 1}/ℙⁿ/ℤ}(T)`. -/
theorem familyOfClosedImmersion_mem' {n : ℕ} {T : Scheme.{u}}
    (J : (projectiveSpaceOver n T).IdealSheafData)
    [Flat (J.subschemeι ≫ (projectiveSpaceOver n T ↘ T))]
    [LocallyOfFinitePresentation (J.subschemeι ≫ (projectiveSpaceOver n T ↘ T))] :
    familyOfClosedImmersion J.subschemeι ∈ families n 1 T := by
  have hP : LocallyOfFinitePresentation (projectiveSpaceOver n T ↘ T) :=
    (finitePresentation_projectiveSpaceOver n T).1
  have hlfp : LocallyOfFinitePresentation J.subschemeι :=
    Stacks.AlgebraicGeometry.locallyOfFinitePresentation_of_comp J.subschemeι
      (projectiveSpaceOver n T ↘ T)
  have hfp : ((Scheme.Modules.pushforward J.subschemeι).obj
      (SheafOfModules.unit J.subscheme.ringCatSheaf)).IsFinitePresentation :=
    Stacks.Flatness.WeilRestriction.isFinitePresentation_pushforwardUnit J.subschemeι
      ⟨hlfp, inferInstance, inferInstance⟩
  exact ProjectiveQuotOverSpace.isFlatFamily_of_iso
    (quotientFamilyOfClosedImmersionIso J.subschemeι).symm
    ⟨hfp, Stacks.Chow.isFlatOver_pushforwardStructureSheaf J.subschemeι _⟩


/-- Pulling the twisting sheaf on relative projective space back along a base change gives
the twisting sheaf on the new projective space. -/
theorem nonempty_pullback_projectiveSpaceTwistingSheaf_iso {S' S : Scheme.{u}}
    (g : S' ⟶ S) (n : ℕ) :
    Nonempty (((Scheme.Modules.pullback
        (Stacks.AlgebraicGeometry.projectiveSpaceOverMap n g)).obj
          (Stacks.AmpleProjectiveImmersion.projectiveSpaceTwistingSheaf n S)) ≅
      Stacks.AmpleProjectiveImmersion.projectiveSpaceTwistingSheaf n S') := by
  let e := (Scheme.Modules.pullbackComp
    (Stacks.AlgebraicGeometry.projectiveSpaceOverMap n g)
    (Stacks.AlgebraicGeometry.projectiveSpaceOver.toIntegralAtUniverse n S)).app
      (Stacks.AmpleProjectiveImmersion.twistingSheafAtUniverse.{u} n)
  rw [Stacks.AlgebraicGeometry.projectiveSpaceOverMap_snd n g] at e
  exact ⟨e⟩

/-- Pushforward of structure sheaves along isomorphic closed immersions over the same base. -/
theorem nonempty_pushforward_unit_iso_of_iso {Z Z' X : Scheme.{u}}
    (f : Z ⟶ X) (f' : Z' ⟶ X) (θ : Z ≅ Z') (h : θ.hom ≫ f' = f) :
    Nonempty (((Scheme.Modules.pushforward f).obj (SheafOfModules.unit Z.ringCatSheaf)) ≅
      ((Scheme.Modules.pushforward f').obj (SheafOfModules.unit Z'.ringCatSheaf))) := by
  let hUnit : (Scheme.Modules.pushforward θ.hom).obj
        (SheafOfModules.unit Z.ringCatSheaf) ≅
      SheafOfModules.unit Z'.ringCatSheaf :=
    HodgeAtoms.pushforwardUnitIsoOfIso θ
  have e : (Scheme.Modules.pushforward (θ.hom ≫ f')).obj
        (SheafOfModules.unit Z.ringCatSheaf) ≅
      (Scheme.Modules.pushforward f').obj (SheafOfModules.unit Z'.ringCatSheaf) :=
    (Scheme.Modules.pushforwardComp θ.hom f').app (SheafOfModules.unit Z.ringCatSheaf) ≪≫
      (Scheme.Modules.pushforward f').mapIso hUnit
  exact ⟨(Scheme.Modules.pushforwardCongr h).symm.app
    (SheafOfModules.unit Z.ringCatSheaf) ≪≫ e⟩

/-- For an ideal sheaf `J` on `ℙⁿ_T` whose closed subscheme is flat and locally of finite
presentation over `T`, base change of `familyOfClosedImmersion J.subschemeι` along
`g : T' ⟶ T` is the family of the inverse-image ideal sheaf `J.comap (ℙⁿ_g)`. -/
theorem baseChange_familyOfClosedImmersion_idealSheaf {n : ℕ} {T' T : Scheme.{u}}
    (g : T' ⟶ T) (J : (Stacks.AlgebraicGeometry.projectiveSpaceOver n T).IdealSheafData)
    [Flat (J.subschemeι ≫ (Stacks.AlgebraicGeometry.projectiveSpaceOver n T ↘ T))]
    [LocallyOfFinitePresentation
      (J.subschemeι ≫ (Stacks.AlgebraicGeometry.projectiveSpaceOver n T ↘ T))] :
    Stacks.AlgebraicGeometry.ProjectiveQuot.baseChange g
      (Stacks.AlgebraicGeometry.ProjectiveQuot.familyOfClosedImmersion J.subschemeι) =
    Stacks.AlgebraicGeometry.ProjectiveQuot.familyOfClosedImmersion
      ((J.comap (Stacks.AlgebraicGeometry.projectiveSpaceOverMap n g)).subschemeι) := by
  classical
  set G := Stacks.AlgebraicGeometry.projectiveSpaceOverMap n g
  set K := Stacks.AlgebraicGeometry.ProjectiveQuot.familyOfClosedImmersion J.subschemeι
  have hfam : K ∈ Stacks.AlgebraicGeometry.ProjectiveQuot.families n 1 T :=
    familyOfClosedImmersion_mem' J
  have hfpK : (Stacks.AlgebraicGeometry.ProjectiveQuot.quotient K).IsFinitePresentation := hfam.1
  have hfamB : Stacks.AlgebraicGeometry.ProjectiveQuot.baseChange g K ∈
      Stacks.AlgebraicGeometry.ProjectiveQuot.families n 1 T' :=
    Stacks.AlgebraicGeometry.ProjectiveQuot.baseChange_mem_families g hfam
  have hfpB : (Stacks.AlgebraicGeometry.ProjectiveQuot.quotient
      (Stacks.AlgebraicGeometry.ProjectiveQuot.baseChange g K)).IsFinitePresentation := hfamB.1
  haveI hflat' : Flat
      ((J.comap G).subschemeι ≫ (Stacks.AlgebraicGeometry.projectiveSpaceOver n T' ↘ T')) := by
    have hpb := J.isPullback_subschemeMap_comap
      (Stacks.AlgebraicGeometry.projectiveSpaceOver n T ↘ T)
      (Stacks.AlgebraicGeometry.isPullback_projectiveSpaceOverMap n g)
    exact MorphismProperty.of_isPullback hpb
      (inferInstance : Flat
        (J.subschemeι ≫ (Stacks.AlgebraicGeometry.projectiveSpaceOver n T ↘ T)))
  haveI hlfp' : LocallyOfFinitePresentation
      ((J.comap G).subschemeι ≫ (Stacks.AlgebraicGeometry.projectiveSpaceOver n T' ↘ T')) := by
    have hpb := J.isPullback_subschemeMap_comap
      (Stacks.AlgebraicGeometry.projectiveSpaceOver n T ↘ T)
      (Stacks.AlgebraicGeometry.isPullback_projectiveSpaceOverMap n g)
    exact MorphismProperty.of_isPullback hpb
      (inferInstance : LocallyOfFinitePresentation
        (J.subschemeι ≫ (Stacks.AlgebraicGeometry.projectiveSpaceOver n T ↘ T)))
  have hfamL : Stacks.AlgebraicGeometry.ProjectiveQuot.familyOfClosedImmersion
      ((J.comap G).subschemeι) ∈
      Stacks.AlgebraicGeometry.ProjectiveQuot.families n 1 T' :=
    familyOfClosedImmersion_mem' (J.comap G)
  have hfpL : (Stacks.AlgebraicGeometry.ProjectiveQuot.quotient
      (Stacks.AlgebraicGeometry.ProjectiveQuot.familyOfClosedImmersion
        ((J.comap G).subschemeι))).IsFinitePresentation := hfamL.1
  refine eq_of_idealSheafDataOfFamily_eq' _ _ hfpB hfpL ?_
  calc Stacks.AlgebraicGeometry.ProjectiveQuot.idealSheafDataOfFamily
        (Stacks.AlgebraicGeometry.ProjectiveQuot.baseChange g K) hfpB
      = (Stacks.AlgebraicGeometry.ProjectiveQuot.idealSheafDataOfFamily K hfpK).comap G :=
        Stacks.AlgebraicGeometry.ProjectiveQuot.idealSheafDataOfFamily_baseChange g hfpK hfpB
    _ = J.subschemeι.ker.comap G := by
        rw [idealSheafDataOfFamily_familyOfClosedImmersion' J.subschemeι hfpK]
    _ = J.comap G := by rw [Scheme.IdealSheafData.ker_subschemeι]
    _ = ((J.comap G).subschemeι).ker := by rw [Scheme.IdealSheafData.ker_subschemeι]
    _ = Stacks.AlgebraicGeometry.ProjectiveQuot.idealSheafDataOfFamily
        (Stacks.AlgebraicGeometry.ProjectiveQuot.familyOfClosedImmersion
          ((J.comap G).subschemeι)) hfpL :=
        (idealSheafDataOfFamily_familyOfClosedImmersion' ((J.comap G).subschemeι) hfpL).symm

/-- The tensor-power comparison of an ample embedding pulls back to any base change. -/
theorem nonempty_pullback_biPow_twistingSheaf_iso
    {V W' S' : Scheme.{u}} {n : ℕ}
    (wv : W' ⟶ V)
    (i : W' ⟶ Stacks.AlgebraicGeometry.projectiveSpaceOver n V)
    (hcomm : i ≫ (Stacks.AlgebraicGeometry.projectiveSpaceOver n V ↘ V) = wv)
    [IsClosedImmersion i]
    (Λv L₁v L₂v : TauCeti.AlgebraicGeometry.InvertibleSheaf W')
    (eΛ : Λv ≅ TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct L₁v L₂v)
    (d : ℕ)
    (e₀ : (TauCeti.tensorPow Λv d).obj ≅
      (Scheme.Modules.pullback i).obj
        (Stacks.AmpleProjectiveImmersion.projectiveSpaceTwistingSheaf n V))
    (σ : S' ⟶ V) :
    let WK := pullback wv σ
    let pW : WK ⟶ W' := pullback.fst wv σ
    let ι : WK ⟶ Stacks.AlgebraicGeometry.projectiveSpaceOver n S' :=
      (pullbackSymmetry wv σ).hom ≫
        graphEmbedding wv i hcomm σ
    Nonempty ((TauCeti.tensorPow
        (TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct
          ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback pW).obj L₁v)
          ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback pW).obj L₂v)) d).obj ≅
      (Scheme.Modules.pullback ι).obj
        (Stacks.AmpleProjectiveImmersion.projectiveSpaceTwistingSheaf n S')) := by
  dsimp only
  set WK := pullback wv σ
  set pW : WK ⟶ W' := pullback.fst wv σ
  set ι : WK ⟶ Stacks.AlgebraicGeometry.projectiveSpaceOver n S' :=
    (pullbackSymmetry wv σ).hom ≫ graphEmbedding wv i hcomm σ
  let P := TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback pW
  have hι_map : ι ≫ Stacks.AlgebraicGeometry.projectiveSpaceOverMap n σ = pW ≫ i := by
    dsimp [ι, pW]
    rw [Category.assoc, graphEmbedding_map, ← Category.assoc,
      pullbackSymmetry_hom_comp_snd]
  have hInv : P.obj (TauCeti.tensorPow Λv d) ≅
      TauCeti.tensorPow (TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct
        (P.obj L₁v) (P.obj L₂v)) d :=
    P.mapTensorPowIso Λv d ≪≫
      TauCeti.tensorPowMapIso
        (P.mapIso eΛ ≪≫
          TauCeti.AlgebraicGeometry.InvertibleSheaf.pullbackTensorProductIso pW L₁v L₂v) d
  let e1 : (TauCeti.tensorPow (TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct
        (P.obj L₁v) (P.obj L₂v)) d).obj ≅
      (Scheme.Modules.pullback pW).obj (TauCeti.tensorPow Λv d).obj :=
    ((ObjectProperty.ι _).mapIso hInv).symm ≪≫
      eqToIso (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback_obj_obj
        pW (TauCeti.tensorPow Λv d))
  let e2 : (Scheme.Modules.pullback pW).obj (TauCeti.tensorPow Λv d).obj ≅
      (Scheme.Modules.pullback pW).obj ((Scheme.Modules.pullback i).obj
        (Stacks.AmpleProjectiveImmersion.projectiveSpaceTwistingSheaf n V)) :=
    (Scheme.Modules.pullback pW).mapIso e₀
  let e3 : (Scheme.Modules.pullback pW).obj ((Scheme.Modules.pullback i).obj
        (Stacks.AmpleProjectiveImmersion.projectiveSpaceTwistingSheaf n V)) ≅
      (Scheme.Modules.pullback (pW ≫ i)).obj
        (Stacks.AmpleProjectiveImmersion.projectiveSpaceTwistingSheaf n V) :=
    (Scheme.Modules.pullbackComp pW i).app
      (Stacks.AmpleProjectiveImmersion.projectiveSpaceTwistingSheaf n V)
  obtain ⟨eTw⟩ := nonempty_pullback_projectiveSpaceTwistingSheaf_iso σ n
  let e4 : (Scheme.Modules.pullback (pW ≫ i)).obj
        (Stacks.AmpleProjectiveImmersion.projectiveSpaceTwistingSheaf n V) ≅
      (Scheme.Modules.pullback ι).obj
        (Stacks.AmpleProjectiveImmersion.projectiveSpaceTwistingSheaf n S') :=
    ((Scheme.Modules.pullback ι).mapIso eTw.symm ≪≫
      (Scheme.Modules.pullbackComp ι
        (Stacks.AlgebraicGeometry.projectiveSpaceOverMap n σ)).app
          (Stacks.AmpleProjectiveImmersion.projectiveSpaceTwistingSheaf n V) ≪≫
      (Scheme.Modules.pullbackCongr hι_map).app
        (Stacks.AmpleProjectiveImmersion.projectiveSpaceTwistingSheaf n V)).symm
  exact ⟨e1 ≪≫ e2 ≪≫ e3 ≪≫ e4⟩


/-- The graph embedding of a base change is the base change of the graph embedding. -/
theorem isPullback_graphEmbedding_baseChange
    {V W' T S' : Scheme.{u}} {n : ℕ}
    (wv : W' ⟶ V)
    (i : W' ⟶ Stacks.AlgebraicGeometry.projectiveSpaceOver n V)
    (hcomm : i ≫ (Stacks.AlgebraicGeometry.projectiveSpaceOver n V ↘ V) = wv)
    [IsClosedImmersion i]
    (t : T ⟶ V) (s : S' ⟶ T)
    (p : pullback wv (s ≫ t) ⟶ pullback t wv)
    (hp_fst : p ≫ pullback.fst t wv = pullback.snd wv (s ≫ t) ≫ s)
    (hp_snd : p ≫ pullback.snd t wv = pullback.fst wv (s ≫ t)) :
    IsPullback p
      ((pullbackSymmetry wv (s ≫ t)).hom ≫ graphEmbedding wv i hcomm (s ≫ t))
      (graphEmbedding wv i hcomm t)
      (Stacks.AlgebraicGeometry.projectiveSpaceOverMap n s) := by
  classical
  let gEt := graphEmbedding wv i hcomm t
  let gEs := graphEmbedding wv i hcomm (s ≫ t)
  let ι : pullback wv (s ≫ t) ⟶ Stacks.AlgebraicGeometry.projectiveSpaceOver n S' :=
    (pullbackSymmetry wv (s ≫ t)).hom ≫ gEs
  have h_over : Stacks.AlgebraicGeometry.projectiveSpaceOverMap n s ≫
      (Stacks.AlgebraicGeometry.projectiveSpaceOver n T ↘ T) =
      (Stacks.AlgebraicGeometry.projectiveSpaceOver n S' ↘ S') ≫ s :=
    Stacks.AlgebraicGeometry.projectiveSpaceOverMap_fst n s
  have hι_map : ι ≫ Stacks.AlgebraicGeometry.projectiveSpaceOverMap n (s ≫ t) =
      pullback.fst wv (s ≫ t) ≫ i := by
    dsimp [ι, gEs]
    rw [Category.assoc, graphEmbedding_map wv i hcomm (s ≫ t), ← Category.assoc,
      pullbackSymmetry_hom_comp_snd]
  have hι_struct : ι ≫ (Stacks.AlgebraicGeometry.projectiveSpaceOver n S' ↘ S') =
      pullback.snd wv (s ≫ t) := by
    dsimp [ι, gEs]
    rw [Category.assoc, graphEmbedding_structure wv i hcomm (s ≫ t),
      pullbackSymmetry_hom_comp_fst]
  have hcomm_sq : p ≫ gEt =
      ι ≫ Stacks.AlgebraicGeometry.projectiveSpaceOverMap n s := by
    refine (Stacks.AlgebraicGeometry.isPullback_projectiveSpaceOverMap n t).hom_ext ?_ ?_
    · change (p ≫ gEt) ≫ Stacks.AlgebraicGeometry.projectiveSpaceOverMap n t =
        (ι ≫ Stacks.AlgebraicGeometry.projectiveSpaceOverMap n s) ≫
          Stacks.AlgebraicGeometry.projectiveSpaceOverMap n t
      calc (p ≫ gEt) ≫ Stacks.AlgebraicGeometry.projectiveSpaceOverMap n t
          = p ≫ (gEt ≫ Stacks.AlgebraicGeometry.projectiveSpaceOverMap n t) := by
              simp only [Category.assoc]
        _ = p ≫ (pullback.snd t wv ≫ i) := by
              rw [graphEmbedding_map wv i hcomm t]
        _ = (p ≫ pullback.snd t wv) ≫ i := by simp only [Category.assoc]
        _ = pullback.fst wv (s ≫ t) ≫ i := by rw [hp_snd]
        _ = ι ≫ Stacks.AlgebraicGeometry.projectiveSpaceOverMap n (s ≫ t) := hι_map.symm
        _ = ι ≫ (Stacks.AlgebraicGeometry.projectiveSpaceOverMap n s ≫
              Stacks.AlgebraicGeometry.projectiveSpaceOverMap n t) := by
              rw [Stacks.AlgebraicGeometry.projectiveSpaceOverMap_comp n s t]
        _ = (ι ≫ Stacks.AlgebraicGeometry.projectiveSpaceOverMap n s) ≫
              Stacks.AlgebraicGeometry.projectiveSpaceOverMap n t :=
              (Category.assoc _ _ _).symm
    · change (p ≫ gEt) ≫ (Stacks.AlgebraicGeometry.projectiveSpaceOver n T ↘ T) =
        (ι ≫ Stacks.AlgebraicGeometry.projectiveSpaceOverMap n s) ≫
          (Stacks.AlgebraicGeometry.projectiveSpaceOver n T ↘ T)
      calc (p ≫ gEt) ≫ (Stacks.AlgebraicGeometry.projectiveSpaceOver n T ↘ T)
          = p ≫ (gEt ≫ (Stacks.AlgebraicGeometry.projectiveSpaceOver n T ↘ T)) := by
              simp only [Category.assoc]
        _ = p ≫ pullback.fst t wv := by
              rw [graphEmbedding_structure wv i hcomm t]
        _ = pullback.snd wv (s ≫ t) ≫ s := hp_fst
        _ = (ι ≫ (Stacks.AlgebraicGeometry.projectiveSpaceOver n S' ↘ S')) ≫ s := by
              rw [hι_struct]
        _ = ι ≫ ((Stacks.AlgebraicGeometry.projectiveSpaceOver n S' ↘ S') ≫ s) := by
              simp only [Category.assoc]
        _ = ι ≫ (Stacks.AlgebraicGeometry.projectiveSpaceOverMap n s ≫
              (Stacks.AlgebraicGeometry.projectiveSpaceOver n T ↘ T)) := by
              rw [← h_over]
        _ = (ι ≫ Stacks.AlgebraicGeometry.projectiveSpaceOverMap n s) ≫
              (Stacks.AlgebraicGeometry.projectiveSpaceOver n T ↘ T) := by
              simp only [Category.assoc]
  let Q := pullback gEt (Stacks.AlgebraicGeometry.projectiveSpaceOverMap n s)
  let qfst : Q ⟶ pullback t wv := pullback.fst gEt
    (Stacks.AlgebraicGeometry.projectiveSpaceOverMap n s)
  let qsnd : Q ⟶ Stacks.AlgebraicGeometry.projectiveSpaceOver n S' :=
    pullback.snd gEt (Stacks.AlgebraicGeometry.projectiveSpaceOverMap n s)
  let toQ : pullback wv (s ≫ t) ⟶ Q := pullback.lift p ι hcomm_sq
  have hcompat : (qfst ≫ pullback.snd t wv) ≫ wv =
      (qsnd ≫ (Stacks.AlgebraicGeometry.projectiveSpaceOver n S' ↘ S')) ≫ (s ≫ t) := by
    calc (qfst ≫ pullback.snd t wv) ≫ wv
        = qfst ≫ (pullback.snd t wv ≫ wv) := by simp only [Category.assoc]
      _ = qfst ≫ (pullback.fst t wv ≫ t) := by
            rw [← pullback.condition (f := t) (g := wv)]
      _ = (qfst ≫ pullback.fst t wv) ≫ t := by simp only [Category.assoc]
      _ = (qfst ≫ (gEt ≫ (Stacks.AlgebraicGeometry.projectiveSpaceOver n T ↘ T))) ≫ t := by
            rw [graphEmbedding_structure wv i hcomm t]
      _ = ((qfst ≫ gEt) ≫ (Stacks.AlgebraicGeometry.projectiveSpaceOver n T ↘ T)) ≫ t := by
            simp only [Category.assoc]
      _ = ((qsnd ≫ Stacks.AlgebraicGeometry.projectiveSpaceOverMap n s) ≫
            (Stacks.AlgebraicGeometry.projectiveSpaceOver n T ↘ T)) ≫ t := by
            rw [pullback.condition]
      _ = (qsnd ≫ (Stacks.AlgebraicGeometry.projectiveSpaceOverMap n s ≫
            (Stacks.AlgebraicGeometry.projectiveSpaceOver n T ↘ T))) ≫ t := by
            simp only [Category.assoc]
      _ = (qsnd ≫ ((Stacks.AlgebraicGeometry.projectiveSpaceOver n S' ↘ S') ≫ s)) ≫ t := by
            rw [h_over]
      _ = qsnd ≫ ((Stacks.AlgebraicGeometry.projectiveSpaceOver n S' ↘ S') ≫ (s ≫ t)) := by
            simp only [Category.assoc]
      _ = (qsnd ≫ (Stacks.AlgebraicGeometry.projectiveSpaceOver n S' ↘ S')) ≫ (s ≫ t) := by
            simp only [Category.assoc]
  let toWK : Q ⟶ pullback wv (s ≫ t) :=
    pullback.lift (qfst ≫ pullback.snd t wv)
      (qsnd ≫ (Stacks.AlgebraicGeometry.projectiveSpaceOver n S' ↘ S')) hcompat
  have h_toQ_fst : toQ ≫ qfst = p := pullback.lift_fst _ _ _
  have h_toQ_snd : toQ ≫ qsnd = ι := pullback.lift_snd _ _ _
  have h_toWK_fst : toWK ≫ pullback.fst wv (s ≫ t) = qfst ≫ pullback.snd t wv :=
    pullback.lift_fst _ _ _
  have h_toWK_snd : toWK ≫ pullback.snd wv (s ≫ t) =
      qsnd ≫ (Stacks.AlgebraicGeometry.projectiveSpaceOver n S' ↘ S') :=
    pullback.lift_snd _ _ _
  have h_inv₁ : toQ ≫ toWK = 𝟙 (pullback wv (s ≫ t)) := by
    refine (IsPullback.of_hasPullback wv (s ≫ t)).hom_ext ?_ ?_
    · calc (toQ ≫ toWK) ≫ pullback.fst wv (s ≫ t)
          = toQ ≫ (toWK ≫ pullback.fst wv (s ≫ t)) := by simp only [Category.assoc]
        _ = toQ ≫ (qfst ≫ pullback.snd t wv) := by rw [h_toWK_fst]
        _ = (toQ ≫ qfst) ≫ pullback.snd t wv := by simp only [Category.assoc]
        _ = p ≫ pullback.snd t wv := by rw [h_toQ_fst]
        _ = pullback.fst wv (s ≫ t) := hp_snd
        _ = 𝟙 (pullback wv (s ≫ t)) ≫ pullback.fst wv (s ≫ t) := by rw [Category.id_comp]
    · calc (toQ ≫ toWK) ≫ pullback.snd wv (s ≫ t)
          = toQ ≫ (toWK ≫ pullback.snd wv (s ≫ t)) := by simp only [Category.assoc]
        _ = toQ ≫ (qsnd ≫ (Stacks.AlgebraicGeometry.projectiveSpaceOver n S' ↘ S')) := by
              rw [h_toWK_snd]
        _ = (toQ ≫ qsnd) ≫ (Stacks.AlgebraicGeometry.projectiveSpaceOver n S' ↘ S') := by
              simp only [Category.assoc]
        _ = ι ≫ (Stacks.AlgebraicGeometry.projectiveSpaceOver n S' ↘ S') := by rw [h_toQ_snd]
        _ = pullback.snd wv (s ≫ t) := hι_struct
        _ = 𝟙 (pullback wv (s ≫ t)) ≫ pullback.snd wv (s ≫ t) := by rw [Category.id_comp]
  have h_toWK_p : toWK ≫ p = qfst := by
    refine (IsPullback.of_hasPullback t wv).hom_ext ?_ ?_
    · calc (toWK ≫ p) ≫ pullback.fst t wv
          = toWK ≫ (p ≫ pullback.fst t wv) := by simp only [Category.assoc]
        _ = toWK ≫ (pullback.snd wv (s ≫ t) ≫ s) := by rw [hp_fst]
        _ = (toWK ≫ pullback.snd wv (s ≫ t)) ≫ s := by simp only [Category.assoc]
        _ = (qsnd ≫ (Stacks.AlgebraicGeometry.projectiveSpaceOver n S' ↘ S')) ≫ s := by
              rw [h_toWK_snd]
        _ = qsnd ≫ ((Stacks.AlgebraicGeometry.projectiveSpaceOver n S' ↘ S') ≫ s) := by
              simp only [Category.assoc]
        _ = qsnd ≫ (Stacks.AlgebraicGeometry.projectiveSpaceOverMap n s ≫
              (Stacks.AlgebraicGeometry.projectiveSpaceOver n T ↘ T)) := by
              rw [← h_over]
        _ = (qsnd ≫ Stacks.AlgebraicGeometry.projectiveSpaceOverMap n s) ≫
              (Stacks.AlgebraicGeometry.projectiveSpaceOver n T ↘ T) := by
              simp only [Category.assoc]
        _ = (qfst ≫ gEt) ≫ (Stacks.AlgebraicGeometry.projectiveSpaceOver n T ↘ T) := by
              rw [pullback.condition]
        _ = qfst ≫ pullback.fst t wv := by
              rw [Category.assoc, graphEmbedding_structure wv i hcomm t]
        _ = qfst ≫ pullback.fst t wv := rfl
    · calc (toWK ≫ p) ≫ pullback.snd t wv
          = toWK ≫ (p ≫ pullback.snd t wv) := by simp only [Category.assoc]
        _ = toWK ≫ pullback.fst wv (s ≫ t) := by rw [hp_snd]
        _ = qfst ≫ pullback.snd t wv := h_toWK_fst
  have h_toWK_ι : toWK ≫ ι = qsnd := by
    refine (Stacks.AlgebraicGeometry.isPullback_projectiveSpaceOverMap n (s ≫ t)).hom_ext ?_ ?_
    · change (toWK ≫ ι) ≫ Stacks.AlgebraicGeometry.projectiveSpaceOverMap n (s ≫ t) =
        qsnd ≫ Stacks.AlgebraicGeometry.projectiveSpaceOverMap n (s ≫ t)
      calc (toWK ≫ ι) ≫ Stacks.AlgebraicGeometry.projectiveSpaceOverMap n (s ≫ t)
          = toWK ≫ (ι ≫ Stacks.AlgebraicGeometry.projectiveSpaceOverMap n (s ≫ t)) := by
              simp only [Category.assoc]
        _ = toWK ≫ (pullback.fst wv (s ≫ t) ≫ i) := by rw [hι_map]
        _ = (toWK ≫ pullback.fst wv (s ≫ t)) ≫ i := by simp only [Category.assoc]
        _ = (qfst ≫ pullback.snd t wv) ≫ i := by rw [h_toWK_fst]
        _ = qfst ≫ (pullback.snd t wv ≫ i) := by simp only [Category.assoc]
        _ = qfst ≫ (gEt ≫ Stacks.AlgebraicGeometry.projectiveSpaceOverMap n t) := by
              rw [graphEmbedding_map wv i hcomm t]
        _ = (qfst ≫ gEt) ≫ Stacks.AlgebraicGeometry.projectiveSpaceOverMap n t := by
              simp only [Category.assoc]
        _ = (qsnd ≫ Stacks.AlgebraicGeometry.projectiveSpaceOverMap n s) ≫
              Stacks.AlgebraicGeometry.projectiveSpaceOverMap n t := by rw [pullback.condition]
        _ = qsnd ≫ (Stacks.AlgebraicGeometry.projectiveSpaceOverMap n s ≫
              Stacks.AlgebraicGeometry.projectiveSpaceOverMap n t) := by simp only [Category.assoc]
        _ = qsnd ≫ Stacks.AlgebraicGeometry.projectiveSpaceOverMap n (s ≫ t) := by
              rw [← Stacks.AlgebraicGeometry.projectiveSpaceOverMap_comp n s t]
        _ = qsnd ≫ Stacks.AlgebraicGeometry.projectiveSpaceOverMap n (s ≫ t) := rfl
    · change (toWK ≫ ι) ≫ (Stacks.AlgebraicGeometry.projectiveSpaceOver n S' ↘ S') =
        qsnd ≫ (Stacks.AlgebraicGeometry.projectiveSpaceOver n S' ↘ S')
      calc (toWK ≫ ι) ≫ (Stacks.AlgebraicGeometry.projectiveSpaceOver n S' ↘ S')
          = toWK ≫ (ι ≫ (Stacks.AlgebraicGeometry.projectiveSpaceOver n S' ↘ S')) := by
              simp only [Category.assoc]
        _ = toWK ≫ pullback.snd wv (s ≫ t) := by rw [hι_struct]
        _ = qsnd ≫ (Stacks.AlgebraicGeometry.projectiveSpaceOver n S' ↘ S') := h_toWK_snd
  have h_inv₂ : toWK ≫ toQ = 𝟙 Q := by
    refine (IsPullback.of_hasPullback gEt
      (Stacks.AlgebraicGeometry.projectiveSpaceOverMap n s)).hom_ext ?_ ?_
    · change (toWK ≫ toQ) ≫ qfst = qfst
      calc (toWK ≫ toQ) ≫ qfst
          = toWK ≫ (toQ ≫ qfst) := by simp only [Category.assoc]
        _ = toWK ≫ p := by rw [h_toQ_fst]
        _ = qfst := h_toWK_p
        _ = (𝟙 Q) ≫ qfst := by rw [Category.id_comp]
    · change (toWK ≫ toQ) ≫ qsnd = qsnd
      calc (toWK ≫ toQ) ≫ qsnd
          = toWK ≫ (toQ ≫ qsnd) := by simp only [Category.assoc]
        _ = toWK ≫ ι := by rw [h_toQ_snd]
        _ = qsnd := h_toWK_ι
        _ = (𝟙 Q) ≫ qsnd := by rw [Category.id_comp]
  let iso : pullback wv (s ≫ t) ≅ Q :=
    { hom := toQ, inv := toWK, hom_inv_id := h_inv₁, inv_hom_id := h_inv₂ }
  exact IsPullback.of_iso_pullback ⟨hcomm_sq⟩ iso h_toQ_fst h_toQ_snd

/-- The fibre subscheme of an ideal sheaf inside the graph embedding is the pullback of
its closed subscheme. -/
theorem isPullback_fibre_subscheme
    {V W' T S' : Scheme.{u}}
    (wv : W' ⟶ V) (t : T ⟶ V) (s : S' ⟶ T)
    (I : (pullback t wv).IdealSheafData)
    (p : pullback wv (s ≫ t) ⟶ pullback t wv)
    (hp_fst : p ≫ pullback.fst t wv = pullback.snd wv (s ≫ t) ≫ s)
    (hp_snd : p ≫ pullback.snd t wv = pullback.fst wv (s ≫ t))
    (eK : pullback (I.subschemeι ≫ pullback.fst t wv) s ⟶
      pullback wv (s ≫ t))
    (heK_fst : eK ≫ pullback.fst wv (s ≫ t) =
      pullback.fst (I.subschemeι ≫ pullback.fst t wv) s ≫ I.subschemeι ≫
        pullback.snd t wv)
    (heK_snd : eK ≫ pullback.snd wv (s ≫ t) =
      pullback.snd (I.subschemeι ≫ pullback.fst t wv) s) :
    IsPullback eK (pullback.fst (I.subschemeι ≫ pullback.fst t wv) s)
      p I.subschemeι := by
  classical
  let z : I.subscheme ⟶ T := I.subschemeι ≫ pullback.fst t wv
  let ZK := pullback z s
  let zfst : ZK ⟶ I.subscheme := pullback.fst z s
  let zsnd : ZK ⟶ S' := pullback.snd z s
  have hcomm_sq : eK ≫ p = zfst ≫ I.subschemeι := by
    refine (IsPullback.of_hasPullback t wv).hom_ext ?_ ?_
    · calc (eK ≫ p) ≫ pullback.fst t wv
          = eK ≫ (p ≫ pullback.fst t wv) := by simp only [Category.assoc]
        _ = eK ≫ (pullback.snd wv (s ≫ t) ≫ s) := by rw [hp_fst]
        _ = (eK ≫ pullback.snd wv (s ≫ t)) ≫ s := by simp only [Category.assoc]
        _ = zsnd ≫ s := by rw [heK_snd]
        _ = zfst ≫ z := (pullback.condition (f := z) (g := s)).symm
        _ = (zfst ≫ I.subschemeι) ≫ pullback.fst t wv := by
              dsimp only [z]
              simp only [Category.assoc]
    · calc (eK ≫ p) ≫ pullback.snd t wv
          = eK ≫ (p ≫ pullback.snd t wv) := by simp only [Category.assoc]
        _ = eK ≫ pullback.fst wv (s ≫ t) := by rw [hp_snd]
        _ = (zfst ≫ I.subschemeι ≫ pullback.snd t wv) := by rw [heK_fst]
        _ = (zfst ≫ I.subschemeι) ≫ pullback.snd t wv := by simp only [Category.assoc]
  let Qe := pullback p I.subschemeι
  let qfst : Qe ⟶ pullback wv (s ≫ t) := pullback.fst p I.subschemeι
  let qsnd : Qe ⟶ I.subscheme := pullback.snd p I.subschemeι
  let toQ : ZK ⟶ Qe := pullback.lift eK zfst hcomm_sq
  have h_toQ_fst : toQ ≫ qfst = eK := pullback.lift_fst _ _ _
  have h_toQ_snd : toQ ≫ qsnd = zfst := pullback.lift_snd _ _ _
  have hcompat : qsnd ≫ z = (qfst ≫ pullback.snd wv (s ≫ t)) ≫ s := by
    calc qsnd ≫ z
        = qsnd ≫ (I.subschemeι ≫ pullback.fst t wv) := rfl
      _ = (qsnd ≫ I.subschemeι) ≫ pullback.fst t wv := by simp only [Category.assoc]
      _ = (qfst ≫ p) ≫ pullback.fst t wv := by rw [pullback.condition]
      _ = qfst ≫ (p ≫ pullback.fst t wv) := by simp only [Category.assoc]
      _ = qfst ≫ (pullback.snd wv (s ≫ t) ≫ s) := by rw [hp_fst]
      _ = (qfst ≫ pullback.snd wv (s ≫ t)) ≫ s := by simp only [Category.assoc]
  let toZK : Qe ⟶ ZK := pullback.lift qsnd
    (qfst ≫ pullback.snd wv (s ≫ t)) hcompat
  have h_toZK_fst : toZK ≫ zfst = qsnd := pullback.lift_fst _ _ _
  have h_toZK_snd : toZK ≫ zsnd = qfst ≫ pullback.snd wv (s ≫ t) :=
    pullback.lift_snd _ _ _
  have h_inv₁ : toQ ≫ toZK = 𝟙 ZK := by
    refine (IsPullback.of_hasPullback z s).hom_ext ?_ ?_
    · change (toQ ≫ toZK) ≫ zfst = zfst
      calc (toQ ≫ toZK) ≫ zfst
          = toQ ≫ (toZK ≫ zfst) := by simp only [Category.assoc]
        _ = toQ ≫ qsnd := by rw [h_toZK_fst]
        _ = zfst := h_toQ_snd
        _ = (𝟙 ZK) ≫ zfst := by rw [Category.id_comp]
    · change (toQ ≫ toZK) ≫ zsnd = zsnd
      calc (toQ ≫ toZK) ≫ zsnd
          = toQ ≫ (toZK ≫ zsnd) := by simp only [Category.assoc]
        _ = toQ ≫ (qfst ≫ pullback.snd wv (s ≫ t)) := by rw [h_toZK_snd]
        _ = (toQ ≫ qfst) ≫ pullback.snd wv (s ≫ t) := by simp only [Category.assoc]
        _ = eK ≫ pullback.snd wv (s ≫ t) := by rw [h_toQ_fst]
        _ = zsnd := heK_snd
        _ = (𝟙 ZK) ≫ zsnd := by rw [Category.id_comp]
  have h_toZK_eK : toZK ≫ eK = qfst := by
    refine (IsPullback.of_hasPullback wv (s ≫ t)).hom_ext ?_ ?_
    · calc (toZK ≫ eK) ≫ pullback.fst wv (s ≫ t)
          = toZK ≫ (eK ≫ pullback.fst wv (s ≫ t)) := by simp only [Category.assoc]
        _ = toZK ≫ (zfst ≫ I.subschemeι ≫ pullback.snd t wv) := by rw [heK_fst]
        _ = (toZK ≫ zfst) ≫ I.subschemeι ≫ pullback.snd t wv := by
              simp only [Category.assoc]
        _ = qsnd ≫ I.subschemeι ≫ pullback.snd t wv := by rw [h_toZK_fst]
        _ = (qfst ≫ p) ≫ pullback.snd t wv := by
              rw [show qfst ≫ p = qsnd ≫ I.subschemeι from
                pullback.condition (f := p) (g := I.subschemeι)]
              simp only [Category.assoc]
        _ = qfst ≫ (p ≫ pullback.snd t wv) := by simp only [Category.assoc]
        _ = qfst ≫ pullback.fst wv (s ≫ t) := by rw [hp_snd]
    · calc (toZK ≫ eK) ≫ pullback.snd wv (s ≫ t)
          = toZK ≫ (eK ≫ pullback.snd wv (s ≫ t)) := by simp only [Category.assoc]
        _ = toZK ≫ zsnd := by rw [heK_snd]
        _ = qfst ≫ pullback.snd wv (s ≫ t) := h_toZK_snd
  have h_inv₂ : toZK ≫ toQ = 𝟙 Qe := by
    refine (IsPullback.of_hasPullback p I.subschemeι).hom_ext ?_ ?_
    · change (toZK ≫ toQ) ≫ qfst = qfst
      calc (toZK ≫ toQ) ≫ qfst
          = toZK ≫ (toQ ≫ qfst) := by simp only [Category.assoc]
        _ = toZK ≫ eK := by rw [h_toQ_fst]
        _ = qfst := h_toZK_eK
        _ = (𝟙 Qe) ≫ qfst := by rw [Category.id_comp]
    · change (toZK ≫ toQ) ≫ qsnd = qsnd
      calc (toZK ≫ toQ) ≫ qsnd
          = toZK ≫ (toQ ≫ qsnd) := by simp only [Category.assoc]
        _ = toZK ≫ zfst := by rw [h_toQ_snd]
        _ = qsnd := h_toZK_fst
        _ = (𝟙 Qe) ≫ qsnd := by rw [Category.id_comp]
  let iso : ZK ≅ Qe :=
    { hom := toQ, inv := toZK, hom_inv_id := h_inv₁, inv_hom_id := h_inv₂ }
  exact IsPullback.of_iso_pullback ⟨hcomm_sq⟩ iso h_toQ_fst h_toQ_snd

/-- Kernel of the fibre subscheme embedded in the projective space is the inverse image of
the graph image ideal sheaf. -/
theorem ker_fibre_baseChange_graphEmbedding
    {V W' T S' : Scheme.{u}} {n : ℕ}
    (wv : W' ⟶ V)
    (i : W' ⟶ Stacks.AlgebraicGeometry.projectiveSpaceOver n V)
    (hcomm : i ≫ (Stacks.AlgebraicGeometry.projectiveSpaceOver n V ↘ V) = wv)
    [IsClosedImmersion i]
    (t : T ⟶ V) (s : S' ⟶ T)
    (I : (pullback t wv).IdealSheafData)
    (p : pullback wv (s ≫ t) ⟶ pullback t wv)
    (hp_fst : p ≫ pullback.fst t wv = pullback.snd wv (s ≫ t) ≫ s)
    (hp_snd : p ≫ pullback.snd t wv = pullback.fst wv (s ≫ t))
    (eK : pullback (I.subschemeι ≫ pullback.fst t wv) s ⟶
      pullback wv (s ≫ t))
    (heK_fst : eK ≫ pullback.fst wv (s ≫ t) =
      pullback.fst (I.subschemeι ≫ pullback.fst t wv) s ≫ I.subschemeι ≫
        pullback.snd t wv)
    (heK_snd : eK ≫ pullback.snd wv (s ≫ t) =
      pullback.snd (I.subschemeι ≫ pullback.fst t wv) s) :
    (eK ≫ ((pullbackSymmetry wv (s ≫ t)).hom ≫
        graphEmbedding wv i hcomm (s ≫ t))).ker =
      (I.map (graphEmbedding wv i hcomm t)).comap
        (Stacks.AlgebraicGeometry.projectiveSpaceOverMap n s) := by
  classical
  let ι : pullback wv (s ≫ t) ⟶ Stacks.AlgebraicGeometry.projectiveSpaceOver n S' :=
    (pullbackSymmetry wv (s ≫ t)).hom ≫ graphEmbedding wv i hcomm (s ≫ t)
  have hA : IsPullback p ι (graphEmbedding wv i hcomm t)
      (Stacks.AlgebraicGeometry.projectiveSpaceOverMap n s) :=
    isPullback_graphEmbedding_baseChange wv i hcomm t s p hp_fst hp_snd
  have hB : IsPullback eK (pullback.fst (I.subschemeι ≫ pullback.fst t wv) s)
      p I.subschemeι :=
    isPullback_fibre_subscheme wv t s I p hp_fst hp_snd eK heK_fst heK_snd
  have hker : eK.ker = I.comap p := by
    rw [AlgebraicGeometry.Scheme.IdealSheafData.ker_eq_comap_of_isPullback
      I.subschemeι hB, Scheme.IdealSheafData.ker_subschemeι]
  have hgE_closed : IsClosedImmersion (graphEmbedding wv i hcomm t) :=
    isClosedImmersion_graphEmbedding wv i hcomm t
  haveI : IsClosedImmersion
      (I.subschemeι ≫ graphEmbedding wv i hcomm t) :=
    IsClosedImmersion.comp I.subschemeι (graphEmbedding wv i hcomm t)
  have hcomap := Scheme.IdealSheafData.comap_map_of_isPullback_of_isClosedImmersion_comp
    I (graphEmbedding wv i hcomm t) hA
  rw [Scheme.Hom.ker_comp eK ι, hker, ← hcomap]

end HodgeAtoms.BihomogeneousHilbert
