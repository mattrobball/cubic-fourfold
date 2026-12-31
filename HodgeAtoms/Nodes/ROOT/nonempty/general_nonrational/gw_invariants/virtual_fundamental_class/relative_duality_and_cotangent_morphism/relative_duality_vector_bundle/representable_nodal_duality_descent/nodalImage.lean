module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.representable_nodal_duality_descent.nodal_cartesian_single_flf_isIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.trace_duality_base_change.dualityTargetTransport_paste
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.representable_nodal_duality_descent.atlas_direct_image_perfect.scheme_perfect_left_dual
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.representable_nodal_duality_descent.native_etale_structure_sheaf_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.representable_nodal_duality_descent.atlas_direct_image_perfect.scheme_perfect_pushforward_single
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_derived_flat_base_change_comparison.mate_agreement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_derived_flat_base_change_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.monoidal_internal_dual_comparison_is_iso
import TauCeti.CategoryTheory.Monoidal.Rigid.Functor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.representable_nodal_duality_descent.shiftedLineBaseChangeIso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.trace_duality_base_change.coefficient_comparison_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change_public.schemeDualityBaseChangeRightTransport.api
import HodgeAtoms.Nodes.«def».derived_structure_sheaf_pushforward_unit.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.nativeEtaleSingleComparison.structure_sheaf_iso.api

public noncomputable section

open CategoryTheory
open AlgebraicGeometry
open CategoryTheory.Limits
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.SchemeEtaleZariski
open HodgeAtoms.Stack
open CategoryTheory.Sheaf MonoidalCategory MonoidalClosed
open scoped Bicategory Pseudofunctor.StrongTrans
open scoped MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)
local notation "ringCatSheaf" => TauCeti.SheafOfModules.ringCatSheaf
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false

attribute [local instance] HasDerivedCategory.standard _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "Ring[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Oet[" X "]" => ringCatSheaf (Ring[X])
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "E[" f "," hS "," hX "]" => inducedEtaleRingedToposMorphism f hS hX
local notation "R(" m ")" => unboundedTotalDirectImage m
local notation "L(" m ")" => ringedToposTotalLeftPullback _ _ m
local notation "Single[" X "]" => DerivedCategory.singleFunctor (Mod[X]) 0
local notation "Square[" Y ";" k "," p ";" f "," a "]" =>
  @HodgeAtoms.Stack.TwoCartesianSquareAt _ _ _ _ _ Y f a k p
local notation "DM[" T "]" => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "J[" T "]" => nativeZariskiDerivedLift T ⋙ L(etaleZariskiRingedToposMorphism T)
set_option quotPrecheck false in
local notation "Db[" X "]" => DerivedCategory.{1} (Mod[X])
local notation "Unit[" X "]" => Functor.obj (Single[X]) (SheafOfModules.unit (Oet[X]))
local notation "K[" f "," hS "," hX "]" => L(E[f,hS,hX])
local notation "F[" f "," hS "," hX "]" => R(E[f,hS,hX])
local notation "OZ[" T "]" => Scheme.Modules.derivedStructureSheaf T
local notation "V₀[" V "]" => Functor.obj (DerivedCategory.singleFunctor _ 0) V
local notation "ω₁[" ω "]" => Functor.obj (DerivedCategory.singleFunctor _ (-1)) ω
set_option quotPrecheck false in
local notation "RZ[" f "]" =>
  Stacks.Duality.derivedPushforward f
set_option quotPrecheck false in
local notation "LZ[" f "]" =>
  @Functor.totalLeftDerived _ _ _ _ _ _
    (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
      DerivedCategory.Q)
    DerivedCategory.Q (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
    _ (Scheme.Modules.hasAbsoluteLeftDerivedPullback f).choose
attribute [local instance] schemeDerivedMonoidal schemeDerivedClosed

/-- Transport of a dual tensor from a degree-zero bundle preserves isomorphisms. -/
theorem dualTensorTransport_single_isIso {C : Scheme.{0}} (N : C.Modules)
    (hN : Scheme.Modules.isFiniteLocallyFree C N)
    {D : Type*} [Category* D] [MonoidalCategory D] [MonoidalClosed D]
    (J : DerivedCategory C.Modules ⥤ D) [J.Monoidal]
    {X : DerivedCategory C.Modules} {A B : D} (a : J.obj V₀[N] ≅ A)
    (b : J.obj X ⟶ B) [IsIso b] : IsIso (dualTensorTransport J a b) := by
  obtain ⟨DN, ⟨pN⟩⟩ := schemeDerivedIsPerfect_exists_leftExactPairing C V₀[N]
    (schemeDerivedIsPerfect_single_of_isFiniteLocallyFree N hN)
  letI := pN
  haveI : IsIso (monoidalInternalDualComparison J V₀[N]) :=
    monoidalInternalDualComparison_isIso J V₀[N] DN
  exact dualTensorTransport_isIso_of_isIso J a

/-- Transport of a dual out of a perfect complex is invertible. -/
theorem dualityTargetTransport_perfect_isIso {C : Scheme.{0}} (P : DerivedCategory C.Modules)
    (hP : Nodes.Concepts.schemeDerivedIsPerfect P)
    {D : Type*} [Category* D] [MonoidalCategory D] [MonoidalClosed D]
    (J : DerivedCategory C.Modules ⥤ D) [J.Monoidal]
    {X : DerivedCategory C.Modules} {A B : D} (a : J.obj P ≅ A)
    (b : J.obj X ⟶ B) [IsIso b] : IsIso (dualityTargetTransport J a b) := by
  obtain ⟨DP, ⟨pP⟩⟩ := schemeDerivedIsPerfect_exists_leftExactPairing C P hP
  letI := pP
  haveI : IsIso (J.ihomComparison P) :=
    Functor.ihomComparison_isIso_of_exactPairing J DP P
  haveI : IsIso ((J.ihomComparison P).app X) := NatIso.isIso_app_of_isIso _ _
  exact dualityTargetTransport_isIso_of_isIso J a

/-- A second transport of the dual of a perfect complex is invertible by pasting. -/
theorem dualityTargetTransport_after_perfect_isIso {C : Scheme.{0}} (P : DerivedCategory C.Modules)
    (hP : Nodes.Concepts.schemeDerivedIsPerfect P)
    {D E : Type*} [Category* D] [Category* E] [MonoidalCategory D] [MonoidalCategory E]
    [MonoidalClosed D] [MonoidalClosed E]
    (J : DerivedCategory C.Modules ⥤ D) [J.Monoidal] (G : D ⥤ E) [G.Monoidal]
    {X : DerivedCategory C.Modules} {A B : D} {A' B' : E} (a : J.obj P ≅ A)
    (b : J.obj X ⟶ B) [IsIso b] (a' : G.obj A ≅ A') (b' : G.obj B ⟶ B') [IsIso b'] :
    IsIso (dualityTargetTransport G a' b') := by
  have h := dualityTargetTransport_paste (G₁ := J) (G₂ := G) (𝟙 (J ⋙ G)) a a'
    (G.mapIso a ≪≫ a') (Category.id_comp _) b b' (G.map b ≫ b') (Category.id_comp _)
  rw [NatTrans.id_app, Category.id_comp] at h
  haveI := dualityTargetTransport_perfect_isIso P hP J a b
  haveI : IsIso (G.map (dualityTargetTransport J a b) ≫ dualityTargetTransport G a' b') := by
    rw [h]
    exact dualityTargetTransport_perfect_isIso P hP (J ⋙ G) _ _
  exact IsIso.of_isIso_comp_left (G.map (dualityTargetTransport J a b)) _

/-- Transfer the six comparison conditions from a finite locally free single to
an isomorphic complex. -/
theorem nodalComparison_of_single_iso {C T C' T' : Scheme.{0}}
    {q : C ⟶ T} {q' : C' ⟶ T'} {g : T' ⟶ T} {k : C' ⟶ C}
    (r : IsPullback k q' q g) [PrestableFamily q]
    [CompactSpace T] [CompactSpace C] [QuasiSeparatedSpace T] [QuasiSeparatedSpace C]
    [CompactSpace T'] [CompactSpace C'] [QuasiSeparatedSpace T'] [QuasiSeparatedSpace C']
    (N : C.Modules) (hN : Scheme.Modules.isFiniteLocallyFree C N) (n : ℤ)
    {X : DerivedCategory C.Modules} (e : (DerivedCategory.singleFunctor C.Modules n).obj N ≅ X) :
    IsSchemeDerivedFlatBaseChangeComparison q g q' k r X := by
  have hs := (IsSchemeDerivedFlatBaseChangeComparison_iff_components q g q' k r _).mp
    (isSchemeDerivedFlatBaseChangeComparison_of_prestableFamily q g q' k r N hN n)
  rw [schemeFlatBaseChangeCmpU_eq, schemeFlatBaseChangeCmpV_eq,
    schemeFlatBaseChangeCmpA_eq, schemeFlatBaseChangeCmpB_eq] at hs
  have hu : IsIso (schemeFlatBaseChangeCmpU q g X) := by
    rw [schemeFlatBaseChangeCmpU_eq]
    exact (NatTrans.isIso_app_iff_of_iso (nativeEtaleDerivedPullbackComparison g)
      ((RZ[q]).mapIso e)).mp hs.1
  have hv : IsIso (schemeFlatBaseChangeCmpV k X) := by
    rw [schemeFlatBaseChangeCmpV_eq]
    exact (NatTrans.isIso_app_iff_of_iso (nativeEtaleDerivedPullbackComparison k) e).mp hs.2.1
  have ha : IsIso (schemeFlatBaseChangeCmpA q X) := by
    rw [schemeFlatBaseChangeCmpA_eq]
    exact (NatTrans.isIso_app_iff_of_iso (nativeEtaleDerivedPushforwardComparison q) e).mp hs.2.2.1
  have hb : IsIso (schemeFlatBaseChangeCmpB q' k X) := by
    rw [schemeFlatBaseChangeCmpB_eq]
    exact (NatTrans.isIso_app_iff_of_iso (nativeEtaleDerivedPushforwardComparison q')
      ((LZ[k]).mapIso e)).mp hs.2.2.2.1
  have hc : IsIso (schemeFlatBaseChangeCmpC q q' g k r X) := by
    rw [show schemeFlatBaseChangeCmpC q q' g k r X =
        (Scheme.Modules.derivedPushforwardBaseChange q q' g k ⟨r.w⟩).app X from
      congrArg (fun h => (Scheme.Modules.derivedPushforwardBaseChange q q' g k h).app X)
        (proof_irrel _ ⟨r.w⟩)]
    exact (NatTrans.isIso_app_iff_of_iso
      (Scheme.Modules.derivedPushforwardBaseChange q q' g k ⟨r.w⟩) e).mp
      (schemeDerivedPushforwardBaseChange_single_isIso_of_isFiniteLocallyFree q g k q' r N hN n)
  have hm := schemeMateAgreement q g q' k r X
  exact IsSchemeDerivedFlatBaseChangeComparison_of_components q g q' k r X hu hv ha hb
    (etaleDerivedBaseChangeSchemeApex_isIso_of_components q g q' k r X hu hv ha hb hc hm) hm

/--A square of coefficient maps induces a square on the direct images. -/
theorem nodalImageSquare {C T C' T' : Scheme.{0}}
    {q : C ⟶ T} {q' : C' ⟶ T'} {g : T' ⟶ T} {k : C' ⟶ C}
    (r : IsPullback k q' q g)
    (sq : Square[(schemeStack C').toSchPseudofunctor;
      schemeStackMap k, schemeStackMap q'; schemeStackMap q, schemeStackMap g])
    (hCell : cartesianSquareCell sq = schemeNodalSquareCell r)
    {X : DerivedCategory C.Modules} {X' : DerivedCategory C'.Modules}
    {A : Db[schemeStack C]} {A' : Db[schemeStack C']}
    (a : (J[C]).obj X ⟶ A) (a' : (J[C']).obj X' ⟶ A')
    (x : (LZ[k]).obj X ⟶ X') (y : (K[schemeStackMap k,DM[C],DM[C']]).obj A ⟶ A')
    (ha : (K[schemeStackMap k,DM[C],DM[C']]).map a ≫ y =
      (nativeEtaleDerivedPullbackComparison k).app X ≫ (J[C']).map x ≫ a') :
    let G := K[schemeStackMap g,DM[T],DM[T']]
    let F := F[schemeStackMap q,DM[T],DM[C]]
    let F' := F[schemeStackMap q',DM[T'],DM[C']]
    let b := nodalCartesianDerivedComparison sq (DM[C]) (DM[T]) (DM[C']) (DM[T'])
    G.map ((nativeEtaleDerivedPushforwardComparison q).app X ≫ F.map a) ≫
        b A ≫ F'.map y =
      (nativeEtaleDerivedPullbackComparison g).app ((RZ[q]).obj X) ≫
        (J[T']).map ((Scheme.Modules.derivedPushforwardBaseChange q q' g k ⟨r.w⟩).app X ≫
          (RZ[q']).map x) ≫
        (nativeEtaleDerivedPushforwardComparison q').app X' ≫ F'.map a' := by
  intro G F F' b
  let K := K[schemeStackMap k,DM[C],DM[C']]
  let m := nativeEtaleDerivedPushforwardComparison q
  let m' := nativeEtaleDerivedPushforwardComparison q'
  let c := (Scheme.Modules.derivedPushforwardBaseChange q q' g k ⟨r.w⟩).app X
  let u := (nativeEtaleDerivedPullbackComparison g).app ((RZ[q]).obj X)
  let v := (nativeEtaleDerivedPullbackComparison k).app X
  have hb : G.map (F.map a) ≫ b A = b ((J[C]).obj X) ≫ F'.map (K.map a) :=
    nodalCartesianDerivedComparison_naturality sq _ _ _ _ a
  have hm : G.map (m.app X) ≫ b ((J[C]).obj X) ≫ F'.map v =
      u ≫ (J[T']).map c ≫ m'.app ((LZ[k]).obj X) := by
    dsimp only [b]
    rw [schemeApexMate r sq hCell]
    have hm0 := (schemeMateAgreement q g q' k r X).symm
    rw [schemeFlatBaseChangeLhs_eq, schemeFlatBaseChangeRhs_eq,
      schemeFlatBaseChangeCmpU_eq, schemeFlatBaseChangeCmpV_eq, schemeFlatBaseChangeCmpA_eq,
      schemeFlatBaseChangeCmpB_eq, schemeFlatBaseChangeCmpCE_eq,
      show schemeFlatBaseChangeCmpC q q' g k r X = c from
        congrArg (fun h => (Scheme.Modules.derivedPushforwardBaseChange q q' g k h).app X)
          (proof_irrel _ ⟨r.w⟩)] at hm0
    exact hm0
  have hn : m'.app ((LZ[k]).obj X) ≫ F'.map ((J[C']).map x) =
      (J[T']).map ((RZ[q']).map x) ≫ m'.app X' := (m'.naturality x).symm
  rw [G.map_comp, Category.assoc, reassoc_of% hb, ← F'.map_comp, ha,
    F'.map_comp, F'.map_comp, reassoc_of% hm, (J[T']).map_comp, Category.assoc]
  exact congrArg (fun z => u ≫ (J[T']).map c ≫ z)
    ((Category.assoc _ _ _).symm.trans
      ((congrArg (fun z => z ≫ F'.map a') hn).trans (Category.assoc _ _ _)))

/-- Changing the native presentations of the two direct images preserves the square. -/
theorem nodalImageSquare_change {A B D E : Type*}
    [Category* A] [Category* B] [Category* D] [Category* E]
    (J : A ⥤ D) (J' : B ⥤ E) (L : A ⥤ B) (G : D ⥤ E) (u : J ⋙ G ⟶ L ⋙ J')
    {W Q : A} {W' Q' : B} {P : D} {P' : E}
    (z : W ⟶ Q) (z' : W' ⟶ Q') (x : L.obj Q ⟶ Q') (w : L.obj W ⟶ W')
    (e : J.obj Q ⟶ P) (e' : J'.obj Q' ⟶ P') (y : G.obj P ⟶ P')
    (hx : G.map e ≫ y = u.app Q ≫ J'.map x ≫ e')
    (hz : L.map z ≫ x = w ≫ z') :
    G.map (J.map z ≫ e) ≫ y = u.app W ≫ J'.map w ≫ J'.map z' ≫ e' := by
  have hn : G.map (J.map z) ≫ u.app Q = u.app W ≫ J'.map (L.map z) := u.naturality z
  rw [G.map_comp, Category.assoc, hx, reassoc_of% hn, ← J'.map_comp_assoc, hz,
    J'.map_comp, Category.assoc]

/-- Two factorizations of a monoidal square induce the same transport on internal Homs. -/
theorem dualityTargetTransport_square
    {A B D E : Type*} [Category* A] [Category* B] [Category* D] [Category* E]
    [MonoidalCategory A] [MonoidalCategory B] [MonoidalCategory D] [MonoidalCategory E]
    [MonoidalClosed A] [MonoidalClosed B] [MonoidalClosed D] [MonoidalClosed E]
    (J : A ⥤ D) (J' : B ⥤ E) (L : A ⥤ B) (G : D ⥤ E)
    [J.Monoidal] [J'.Monoidal] [L.Monoidal] [G.Monoidal]
    (u : J ⋙ G ⟶ L ⋙ J') [NatTrans.IsMonoidal u]
    {P O : A} {P' O' : B} {Y U : D} {Y' U' : E}
    (p : J.obj P ≅ Y) (p' : J'.obj P' ≅ Y') (x : L.obj P ≅ P') (y : G.obj Y ≅ Y')
    (s : J.obj O ⟶ U) (s' : J'.obj O' ⟶ U') (v : L.obj O ⟶ O') (w : G.obj U ⟶ U')
    (hp : G.map p.hom ≫ y.hom = u.app P ≫ J'.map x.hom ≫ p'.hom)
    (hs : G.map s ≫ w = u.app O ≫ J'.map v ≫ s') :
    G.map (dualityTargetTransport J p s) ≫ dualityTargetTransport G y w =
      u.app ((ihom P).obj O) ≫ J'.map (dualityTargetTransport L x v) ≫
        dualityTargetTransport J' p' s' := by
  have h := dualityTargetTransport_paste (G₁ := J) (G₂ := G) (𝟙 (J ⋙ G))
    p y (G.mapIso p ≪≫ y) (Category.id_comp _) s w (G.map s ≫ w) (Category.id_comp _)
  rw [NatTrans.id_app, Category.id_comp] at h
  exact h.trans (dualityTargetTransport_paste u x p' (G.mapIso p ≪≫ y)
    hp.symm v s' (G.map s ≫ w) hs.symm).symm

/-- An invertible coefficient square induces an invertible direct-image square. -/
theorem nodalImageIso {C T C' T' : Scheme.{0}}
    {q : C ⟶ T} {q' : C' ⟶ T'} {g : T' ⟶ T} {k : C' ⟶ C}
    (r : IsPullback k q' q g)
    (sq : Square[(schemeStack C').toSchPseudofunctor;
      schemeStackMap k, schemeStackMap q'; schemeStackMap q, schemeStackMap g])
    (hCell : cartesianSquareCell sq = schemeNodalSquareCell r)
    {X : DerivedCategory C.Modules} {X' : DerivedCategory C'.Modules}
    {A : Db[schemeStack C]} {A' : Db[schemeStack C']}
    (a : (J[C]).obj X ⟶ A) (a' : (J[C']).obj X' ⟶ A')
    (x : (LZ[k]).obj X ⟶ X') (y : (K[schemeStackMap k,DM[C],DM[C']]).obj A ⟶ A')
    (ha : (K[schemeStackMap k,DM[C],DM[C']]).map a ≫ y =
      (nativeEtaleDerivedPullbackComparison k).app X ≫ (J[C']).map x ≫ a')
    [IsIso a] [IsIso a'] [IsIso x] [IsIso y]
    (hc : IsSchemeDerivedFlatBaseChangeComparison q g q' k r X) :
    let G := K[schemeStackMap g,DM[T],DM[T']]
    let F := F[schemeStackMap q,DM[T],DM[C]]
    let F' := F[schemeStackMap q',DM[T'],DM[C']]
    let b := nodalCartesianDerivedComparison sq (DM[C]) (DM[T]) (DM[C']) (DM[T'])
    let e := (nativeEtaleDerivedPushforwardComparison q).app X ≫ F.map a
    let e' := (nativeEtaleDerivedPushforwardComparison q').app X' ≫ F'.map a'
    let z := (Scheme.Modules.derivedPushforwardBaseChange q q' g k ⟨r.w⟩).app X ≫ (RZ[q']).map x
    let t := b A ≫ F'.map y
    IsIso e ∧ IsIso e' ∧ IsIso t ∧
      G.map e ≫ t = (nativeEtaleDerivedPullbackComparison g).app ((RZ[q]).obj X) ≫
        (J[T']).map z ≫ e' := by
  intro G F F' b e e' z t
  have hs := (IsSchemeDerivedFlatBaseChangeComparison_iff_components q g q' k r X).mp hc
  haveI : IsIso ((nativeEtaleDerivedPushforwardComparison q).app X) := hs.2.2.1
  haveI : IsIso ((nativeEtaleDerivedPushforwardComparison q').app X') :=
    (NatTrans.isIso_app_iff_of_iso (nativeEtaleDerivedPushforwardComparison q')
      (asIso x)).mp hs.2.2.2.1
  haveI : IsIso (b ((J[C]).obj X)) := by
    dsimp only [b]
    rw [schemeApexMate r sq hCell]
    exact hs.2.2.2.2.1
  haveI : IsIso (G.map (F.map a) ≫ b A) := by
    have hn : G.map (F.map a) ≫ b A = b ((J[C]).obj X) ≫
        F'.map ((K[schemeStackMap k,DM[C],DM[C']]).map a) :=
      nodalCartesianDerivedComparison_naturality sq _ _ _ _ a
    rw [hn]
    infer_instance
  haveI : IsIso (b A) := IsIso.of_isIso_comp_left (G.map (F.map a)) _
  exact ⟨by unfold e; infer_instance, by unfold e'; infer_instance,
    by unfold t; infer_instance, nodalImageSquare r sq hCell a a' x y ha⟩

/-- The square on direct images of perfect complexes induces the square on their duals. -/
theorem nodalDualImage {T T' : Scheme.{0}} (g : T' ⟶ T)
    [J[T].Monoidal] [J[T'].Monoidal]
    [MonoidalClosed Db[schemeStack T]] [MonoidalClosed Db[schemeStack T']]
    {P : DerivedCategory T.Modules} {P' : DerivedCategory T'.Modules}
    (hP : Nodes.Concepts.schemeDerivedIsPerfect P)
    (hP' : Nodes.Concepts.schemeDerivedIsPerfect P')
    {Y : Db[schemeStack T]} {Y' : Db[schemeStack T']}
    (e : (J[T]).obj P ≅ Y) (e' : (J[T']).obj P' ≅ Y')
    (x : (LZ[g]).obj P ⟶ P') (hx : IsIso x)
    (y : (K[schemeStackMap g,DM[T],DM[T']]).obj Y ≅ Y')
    (hg : schemeDerivedPullbackIsStrong g)
    (hmon :
      letI : K[schemeStackMap g,DM[T],DM[T']].Braided :=
        pullback_symmetric_monoidal _ _ E[schemeStackMap g,DM[T],DM[T']]
      letI : LZ[g].OplaxMonoidal := schemeDerivedPullbackOplax g
      letI : IsIso (Functor.OplaxMonoidal.η LZ[g]) := hg.2
      letI : ∀ A B, IsIso (Functor.OplaxMonoidal.δ LZ[g] A B) := hg.1
      letI : LZ[g].Monoidal := Functor.Monoidal.ofOplaxMonoidal LZ[g]
      NatTrans.IsMonoidal (nativeEtaleDerivedPullbackComparison g))
    (hp : (K[schemeStackMap g,DM[T],DM[T']]).map e.hom ≫ y.hom =
      (nativeEtaleDerivedPullbackComparison g).app P ≫ (J[T']).map x ≫ e'.hom)
    (hu : (K[schemeStackMap g,DM[T],DM[T']]).map (nativeEtaleStructureSheaf T) ≫
      etaleStructureSheafPullback (schemeStackMap g) (DM[T]) (DM[T']) =
      (nativeEtaleDerivedPullbackComparison g).app OZ[T] ≫
      (J[T']).map (Scheme.Modules.derivedPullbackStructureSheafIso g).hom ≫
      nativeEtaleStructureSheaf T') :
    let G := K[schemeStackMap g,DM[T],DM[T']]
    letI : G.Braided := pullback_symmetric_monoidal _ _ E[schemeStackMap g,DM[T],DM[T']]
    let d := dualityTargetTransport J[T] e (nativeEtaleStructureSheaf T)
    let d' := dualityTargetTransport J[T'] e' (nativeEtaleStructureSheaf T')
    let t := dualityTargetTransport G y
      (etaleStructureSheafPullback (schemeStackMap g) (DM[T]) (DM[T']))
    IsIso d ∧ IsIso d' ∧ IsIso t ∧ G.map d ≫ t =
      (nativeEtaleDerivedPullbackComparison g).app ((ihom P).obj OZ[T]) ≫
        (J[T']).map (schemeDualityBaseChangeRight g x hx hg) ≫ d' := by
  intro G
  letI : G.Braided := pullback_symmetric_monoidal _ _ E[schemeStackMap g,DM[T],DM[T']]
  intro d d' t
  letI := hx
  letI : LZ[g].OplaxMonoidal := schemeDerivedPullbackOplax g
  letI : IsIso (Functor.OplaxMonoidal.η LZ[g]) := hg.2
  letI : ∀ A B, IsIso (Functor.OplaxMonoidal.δ LZ[g] A B) := hg.1
  letI : LZ[g].Monoidal := Functor.Monoidal.ofOplaxMonoidal LZ[g]
  haveI : NatTrans.IsMonoidal (nativeEtaleDerivedPullbackComparison g) := hmon
  haveI := nativeEtaleStructureSheaf_isIso T
  haveI := nativeEtaleStructureSheaf_isIso T'
  haveI := etaleStructureSheafPullback_isIso (schemeStackMap g) (DM[T]) (DM[T'])
  refine ⟨dualityTargetTransport_perfect_isIso P hP J[T] e (nativeEtaleStructureSheaf T),
    dualityTargetTransport_perfect_isIso P' hP' J[T'] e' (nativeEtaleStructureSheaf T'),
    dualityTargetTransport_after_perfect_isIso P hP J[T] G e (nativeEtaleStructureSheaf T)
      y (etaleStructureSheafPullback (schemeStackMap g) (DM[T]) (DM[T'])), ?_⟩
  rw [schemeDualityBaseChangeRight_eq_dualityTargetTransport g x hx hg]
  exact dualityTargetTransport_square J[T] J[T'] LZ[g] G (nativeEtaleDerivedPullbackComparison g)
    e e' (asIso x) y (nativeEtaleStructureSheaf T) (nativeEtaleStructureSheaf T')
    (Scheme.Modules.derivedPullbackStructureSheafIso g).hom
    (etaleStructureSheafPullback (schemeStackMap g) (DM[T]) (DM[T'])) hp hu

/-- Transport through isomorphic presentations of the native direct images. -/
theorem nodalImageIso_change {C T C' T' : Scheme.{0}}
    {q : C ⟶ T} {q' : C' ⟶ T'} {g : T' ⟶ T} {k : C' ⟶ C}
    (r : IsPullback k q' q g)
    (sq : Square[(schemeStack C').toSchPseudofunctor;
      schemeStackMap k, schemeStackMap q'; schemeStackMap q, schemeStackMap g])
    (hCell : cartesianSquareCell sq = schemeNodalSquareCell r)
    {X : DerivedCategory C.Modules} {X' : DerivedCategory C'.Modules}
    {A : Db[schemeStack C]} {A' : Db[schemeStack C']}
    (a : (J[C]).obj X ⟶ A) (a' : (J[C']).obj X' ⟶ A')
    (x : (LZ[k]).obj X ⟶ X') (y : (K[schemeStackMap k,DM[C],DM[C']]).obj A ⟶ A')
    (ha : (K[schemeStackMap k,DM[C],DM[C']]).map a ≫ y =
      (nativeEtaleDerivedPullbackComparison k).app X ≫ (J[C']).map x ≫ a')
    [IsIso a] [IsIso a'] [IsIso x] [IsIso y]
    (hc : IsSchemeDerivedFlatBaseChangeComparison q g q' k r X)
    {W : DerivedCategory T.Modules} {W' : DerivedCategory T'.Modules}
    (β : W ⟶ (RZ[q]).obj X) (β' : W' ⟶ (RZ[q']).obj X')
    [IsIso β] [IsIso β'] (w : (LZ[g]).obj W ⟶ W')
    (hw : (LZ[g]).map β ≫
      (Scheme.Modules.derivedPushforwardBaseChange q q' g k ⟨r.w⟩).app X ≫ (RZ[q']).map x =
        w ≫ β') :
    let G := K[schemeStackMap g,DM[T],DM[T']]
    let F := F[schemeStackMap q,DM[T],DM[C]]
    let F' := F[schemeStackMap q',DM[T'],DM[C']]
    let b := nodalCartesianDerivedComparison sq (DM[C]) (DM[T]) (DM[C']) (DM[T'])
    let e := (nativeEtaleDerivedPushforwardComparison q).app X ≫ F.map a
    let e' := (nativeEtaleDerivedPushforwardComparison q').app X' ≫ F'.map a'
    let z := (Scheme.Modules.derivedPushforwardBaseChange q q' g k ⟨r.w⟩).app X ≫ (RZ[q']).map x
    let t := b A ≫ F'.map y
    IsIso ((J[T]).map β ≫ e) ∧ IsIso ((J[T']).map β' ≫ e') ∧ IsIso t ∧
      G.map ((J[T]).map β ≫ e) ≫ t = (nativeEtaleDerivedPullbackComparison g).app W ≫
        (J[T']).map w ≫ (J[T']).map β' ≫ e' := by
  intro G F F' b e e' z t
  obtain ⟨he, he', ht, hs⟩ := nodalImageIso r sq hCell a a' x y ha hc
  haveI : IsIso e := he
  haveI : IsIso e' := he'
  refine ⟨by infer_instance, by infer_instance, ht, ?_⟩
  exact nodalImageSquare_change J[T] J[T'] LZ[g] G (nativeEtaleDerivedPullbackComparison g)
    β β' z w e e' t hs hw

local notation "ω[" p "]" => schemeNodalDualizingLine (𝟙 _) p p (Category.comp_id p)

/-- Base change on the direct image of the shifted nodal line is invertible. -/
theorem schemeShiftedLineBaseChange_isIso
    {C T C' T' : Scheme.{0}}
    [CompactSpace T] [QuasiSeparatedSpace T]
    [CompactSpace T'] [QuasiSeparatedSpace T']
    [CompactSpace C] [QuasiSeparatedSpace C]
    [CompactSpace C'] [QuasiSeparatedSpace C']
    {q : C ⟶ T} {q' : C' ⟶ T'} {g : T' ⟶ T} {k : C' ⟶ C}
    (r_sq : IsPullback k q' q g)
    [hPre : PrestableFamily q] :
    IsIso ((Scheme.Modules.derivedPushforwardBaseChange q q' g k ⟨r_sq.w⟩).app ω₁[ω[q]] ≫
      (RZ[q']).map (schemeShiftedLinePullback q q' g k r_sq hPre)) := by
  letI : PrestableFamily q' := PrestableFamily.of_isPullback r_sq
  have hcomp : ∀ (X : DerivedCategory C.Modules) (X' : DerivedCategory C'.Modules)
      (u : (LZ[k]).obj X ⟶ X'),
      IsIso ((Scheme.Modules.derivedPushforwardBaseChange q q' g k ⟨r_sq.w⟩).app X) →
      IsIso u →
      IsIso ((Scheme.Modules.derivedPushforwardBaseChange q q' g k ⟨r_sq.w⟩).app X ≫
        (RZ[q']).map u) := by
    as_aux_lemma =>
      intro X X' u hc hu
      haveI : IsIso ((RZ[q']).map u) := Functor.map_isIso _ _
      exact IsIso.comp_isIso
  exact hcomp ω₁[ω[q]] ω₁[ω[q']] (schemeShiftedLinePullback q q' g k r_sq hPre)
    (schemeDerivedPushforwardBaseChange_nodalLine_isIso r_sq)
    (schemeShiftedLinePullback_isIso q q' g k r_sq hPre)

end HodgeAtoms
