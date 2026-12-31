module

public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.face_coker_pull
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.face_quotient_generators
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.differential_degree_derivation
public import HodgeAtoms.Nodes.Concepts.cech_cotangent_cochain_split
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.face_relative_quotient
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.face_differential
import HodgeAtoms.Nodes.Concepts.dm_relative_differential_on_square
import HodgeAtoms.Nodes.Concepts.dm_relative_differential_chain_rule
import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.relative_differential_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.coarse_moduli_pushforward_principal_divisor.comparison_exists_unique.pullback_exists
import Mathlib.Algebra.Homology.ShortComplex.Exact
import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
open SimplicialSpaceEtaleSite

universe u

attribute [local irreducible] HodgeAtoms.sheafDifferentialPair
attribute [local irreducible] HodgeAtoms.Stack.inducedEtaleRingedToposMorphism
attribute [local irreducible] HodgeAtoms.Stack.structureSheafCommRing



local notation "Level" X:arg => StackInGroupoids.toSchPseudofunctor (ofAlgSpace X)
local notation "Chart" X:arg => AlgebraicSpaceEtaleObject (Level X)
local notation "Ring" X:arg => structureSheafCommRing (Level X)
local notation "Incl" D:arg n:arg => SimplicialSpaceEtaleSite.degreeInclusion D n
local notation "SpaceMap" f:arg =>
  HodgeAtoms.Stack.ofPresheafHom
    (InducedCategory.Hom.hom f : AlgSpace.toPresheaf.obj _ ⟶ AlgSpace.toPresheaf.obj _)
local notation "EtMap" X:arg Y:arg f:arg =>
  inducedEtaleRingedToposMorphism (SpaceMap f)
    (algebraicSpace_isDeligneMumford Y) (algebraicSpace_isDeligneMumford X)


local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)





local notation "Tot" X:arg => SimplicialSpaceEtaleSite.structureSheaf X
local notation "Top" X:arg => SimplicialSpaceEtaleSite.topology X

private theorem relativeCokernelFactor
    {X Y X' Y' P' : AlgSpace.{u}} (p : Y ⟶ X) (p' : Y' ⟶ X')
    (f : X' ⟶ X) (g : Y' ⟶ Y) (h : g ≫ p = p' ≫ f)
    (r' : Y' ⟶ P') (j' : P' ⟶ Y) (s' : P' ⟶ X')
    (hj' : r' ≫ j' = g) (hs' : r' ≫ s' = p')
    (hc' : @IsTwoCartesian (ofAlgSpace P') (ofAlgSpace Y) (ofAlgSpace X') (ofAlgSpace X)
        (SpaceMap j') (SpaceMap s') (SpaceMap p) (SpaceMap f))
    {df} (hdf : DmRelativeDifferentialOnSections (algebraicSpace_isDeligneMumford X)
      (algebraicSpace_isDeligneMumford Y) (algebraicSpace_isDeligneMumford X')
      (algebraicSpace_isDeligneMumford Y') (SpaceMap p) (SpaceMap p') (SpaceMap g) df) :
    ∃ (q : (sheafDifferentialPair (EtMap Y' X' p').structureMap).1 ⟶
        (sheafDifferentialPair (EtMap Y' P' r').structureMap).1)
      (w0 : df ≫ q = 0),
      (ShortComplex.mk df q w0).Exact ∧ Epi q ∧
      ∀ (V : Chart Y') (b : (Ring Y').obj.obj (op V)),
        q.val.app (op V) ((sheafDifferentialPair (EtMap Y' X' p').structureMap).2.d (X := op V) b) =
          (sheafDifferentialPair (EtMap Y' P' r').structureMap).2.d (X := op V) b := by
  subst g p'
  have htri : (SpaceMap r').vcomp (SpaceMap s') =
      (SpaceMap (r' ≫ s')).vcomp (SpaceMap (𝟙 X')) := by
    have hL : (SpaceMap r').vcomp (SpaceMap s') = SpaceMap (r' ≫ s') :=
      (ofPresheafHom_comp_algSpace (A := Y') (B := P') (C := X') r'.hom s'.hom).symm
    have hR : (SpaceMap (r' ≫ s')).vcomp (SpaceMap (𝟙 X')) = SpaceMap (r' ≫ s') := by
      have hid : SpaceMap (𝟙 X') =
          Pseudofunctor.StrongTrans.id (ofAlgSpace X').toSchPseudofunctor :=
        (strongTrans_id_ofPresheafHom_algSpace (A := X')).symm
      rw [hid]
      exact strongTrans_vcomp_id_algSpace (SpaceMap (r' ≫ s'))
    exact hL.trans hR.symm
  obtain ⟨a, ha, -⟩ := dmRelativeDifferentialOnSquare
    (algebraicSpace_isDeligneMumford X') (algebraicSpace_isDeligneMumford P')
    (algebraicSpace_isDeligneMumford X') (algebraicSpace_isDeligneMumford Y')
    (SpaceMap s') (SpaceMap (r' ≫ s')) (SpaceMap r') (SpaceMap (𝟙 X')) (eqToIso htri)
  obtain ⟨q, hwa, hex, hepi, hq_d⟩ :=
    algSpaceEtaleDifferentials_relativeQuotient_derivation r' s' ha
  have _ : Epi q := hepi
  have hcok_a : IsColimit (CokernelCofork.ofπ q hwa) := hex.gIsCokernel
  obtain ⟨e, he, -⟩ := dmRelativeDifferentialBaseChange
    (algebraicSpace_isDeligneMumford X) (algebraicSpace_isDeligneMumford Y)
    (algebraicSpace_isDeligneMumford X') (algebraicSpace_isDeligneMumford P')
    (SpaceMap p) (SpaceMap s') (SpaceMap f) (SpaceMap j') hc'
  have H := dmRelativeDifferentialChainRule _ _ _ _ _ _ _ _ _ _ _ ha he
  have hcomp : SpaceMap (r' ≫ j') = (SpaceMap r').vcomp (SpaceMap j') :=
    ofPresheafHom_comp_algSpace (A := Y') (B := P') (C := Y) r'.hom j'.hom
  have hsq : (SpaceMap (r' ≫ j')).vcomp (SpaceMap p) =
      (SpaceMap (r' ≫ s')).vcomp (SpaceMap f) := by
    rw [← ofPresheafHom_comp_algSpace (A := Y') (B := Y) (C := X),
      ← ofPresheafHom_comp_algSpace (A := Y') (B := X') (C := X)]
    exact congrArg (fun m : Y' ⟶ X => SpaceMap m) h
  have hu := dmRelativeDifferentialOnSquare
    (algebraicSpace_isDeligneMumford X) (algebraicSpace_isDeligneMumford Y)
    (algebraicSpace_isDeligneMumford X') (algebraicSpace_isDeligneMumford Y')
    (SpaceMap p) (SpaceMap (r' ≫ s')) (SpaceMap (r' ≫ j')) (SpaceMap f) (eqToIso hsq)
  rw [hcomp] at hu
  revert df
  rw [hcomp]
  intro df hdf
  let fr : StackInGroupoids.Hom (ofAlgSpace Y') (ofAlgSpace P') := SpaceMap r'
  let fj : StackInGroupoids.Hom (ofAlgSpace P') (ofAlgSpace Y) := SpaceMap j'
  let Mfac := (sheafDifferentialPair (EtMap Y X p).structureMap).1
  let Ms := (sheafDifferentialPair (EtMap P' X' s').structureMap).1
  let eComp := dmModulePullbackComp fr fj
    (algebraicSpace_isDeligneMumford Y') (algebraicSpace_isDeligneMumford P')
    (algebraicSpace_isDeligneMumford Y)
  let uIso : (dmModulePullback (fr.vcomp fj)
      (algebraicSpace_isDeligneMumford Y) (algebraicSpace_isDeligneMumford Y')).obj Mfac ≅
    (dmModulePullback fr (algebraicSpace_isDeligneMumford P')
      (algebraicSpace_isDeligneMumford Y')).obj Ms :=
    eComp.symm.app Mfac ≪≫
      (dmModulePullback fr (algebraicSpace_isDeligneMumford P')
        (algebraicSpace_isDeligneMumford Y')).mapIso e
  have hdf_eq : df = uIso.hom ≫ a := by
    rw [hu.unique hdf H]
    exact (Category.assoc _ _ a).symm
  have hwdf : df ≫ q = 0 :=
    (congrArg (fun m => m ≫ q) hdf_eq).trans
      ((Category.assoc uIso.hom a q).trans
        ((congrArg (fun m => uIso.hom ≫ m) hwa).trans comp_zero))
  have hiff : ∀ ⦃W' : SheafOfModules.{u + 1} (ringCatSheaf (Ring Y'))⦄
      (ψ : (sheafDifferentialPair (EtMap Y' X' (r' ≫ s')).structureMap).1 ⟶ W'),
      a ≫ ψ = 0 ↔ df ≫ ψ = 0 := by
    intro W' ψ
    constructor
    · intro hψ
      exact (congrArg (fun m => m ≫ ψ) hdf_eq).trans
        ((Category.assoc uIso.hom a ψ).trans
          ((congrArg (fun m => uIso.hom ≫ m) hψ).trans comp_zero))
    · intro hψ
      apply (cancel_epi uIso.hom).mp
      exact ((Category.assoc uIso.hom a ψ).symm).trans
        (((congrArg (fun m => m ≫ ψ) hdf_eq).symm).trans
          (hψ.trans comp_zero.symm))
  have hcok_df : IsColimit (CokernelCofork.ofπ q hwdf) :=
    CokernelCofork.isColimitOfIsColimitOfIff' hcok_a df hiff
  exact ⟨q, hwdf, ShortComplex.exact_of_g_is_cokernel (ShortComplex.mk df q hwdf) hcok_df,
    epi_of_isColimit_cofork hcok_df, hq_d⟩

private theorem relativeCokernelIso
    {C' D' : Type (u + 2)} [Category.{u + 1} C'] [Category.{u + 1} D']
    [Abelian D'] {P' Q' : C' ⥤ D'} (τ' : P' ⟶ Q') (M' : C')
    {A' B' K' : D'} (u' : A' ≅ P'.obj M') (w' : Q'.obj M' ≅ B')
    (q' : B' ⟶ K') (hw' : (u'.hom ≫ τ'.app M' ≫ w'.hom) ≫ q' = 0)
    (hc' : IsColimit (CokernelCofork.ofπ q' hw')) :
    ∃ i : K' ≅ (cokernel τ').obj M',
      (w'.hom ≫ q') ≫ i.hom = (cokernel.π τ').app M' := by
  have hiff : ∀ ⦃W' : D'⦄ (ψ : B' ⟶ W'),
      (u'.hom ≫ τ'.app M' ≫ w'.hom) ≫ ψ = 0 ↔ τ'.app M' ≫ w'.hom ≫ ψ = 0 := by
    intro W' ψ
    rw [Category.assoc, Category.assoc]
    constructor
    · intro hψ; exact (cancel_epi u'.hom).mp (by rw [hψ, comp_zero])
    · intro hψ; rw [hψ, comp_zero]
  have hc_τ : IsColimit (CokernelCofork.ofπ (f := τ'.app M') (w'.hom ≫ q')
      (by rw [← hiff]; exact hw')) :=
    CokernelCofork.isColimitOfIsColimitOfIff hc' (τ'.app M') w' hiff
  let e_cok := hc_τ.coconePointUniqueUpToIso (cokernelIsCokernel (τ'.app M'))
  let e_ev : (cokernel τ').obj M' ≅ cokernel (τ'.app M') :=
    PreservesCokernel.iso ((evaluation C' D').obj M') τ'
  refine ⟨e_cok ≪≫ e_ev.symm, ?_⟩
  have h1 : (w'.hom ≫ q') ≫ e_cok.hom = cokernel.π (τ'.app M') :=
    hc_τ.comp_coconePointUniqueUpToIso_hom (cokernelIsCokernel (τ'.app M'))
      WalkingParallelPair.one
  have h2 : (cokernel.π τ').app M' ≫ e_ev.hom = cokernel.π (τ'.app M') :=
    PreservesCokernel.π_iso_hom ((evaluation C' D').obj M') τ'
  change (w'.hom ≫ q') ≫ e_cok.hom ≫ e_ev.inv = (cokernel.π τ').app M'
  exact ((Category.assoc (w'.hom ≫ q') e_cok.hom e_ev.inv).symm).trans
    ((congrArg (fun m => m ≫ e_ev.inv) h1).trans
      (((congrArg (fun m => m ≫ e_ev.inv) h2).symm).trans
        ((Category.assoc ((cokernel.π τ').app M') e_ev.hom e_ev.inv).trans
          ((congrArg (fun m => (cokernel.π τ').app M' ≫ m) e_ev.hom_inv_id).trans
            (Category.comp_id _)))))

/-- The face cokernel of relative differentials represents differentials
relative to the face fibre product, with the same universal generators. -/
theorem simplicialFace_relativeCokernel
    {U S : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}} (t : U ⟶ S)
    {k n : SemiSimplexCategoryᵒᵖ} (φ : k ⟶ n)
    {P : AlgSpace.{u}} (r : U.obj k ⟶ P) (j : P ⟶ U.obj n) (s : P ⟶ S.obj k)
    (hj : r ≫ j = U.map φ) (hs : r ≫ s = t.app k)
    (hc : @IsTwoCartesian (ofAlgSpace P) (ofAlgSpace (U.obj n)) (ofAlgSpace (S.obj k)) (ofAlgSpace (S.obj n))
        (SpaceMap j) (SpaceMap s) (SpaceMap (t.app n)) (SpaceMap (S.map φ))) :
    let M := (sheafDifferentialPair (Ringed t).structureMap).1
    let τ := (faceMap_isIso_iff_simplicialFaceCartesian (D := U) φ).choose
    let x := (fun (V : Chart (U.obj k)) (b : (Ring (U.obj k)).obj.obj (op V)) =>
      (degreeRestriction_sheafDifferentialPair_iso_derivation t k).choose.inv.val.app (op V)
        ((sheafDifferentialPair (EtMap (U.obj k) (S.obj k) (t.app k)).structureMap).2.d b))
    let mr := EtMap (U.obj k) P r
    let D := sheafDifferentialPair mr.structureMap
    let d : ∀ (V : Chart (U.obj k)), (Ring (U.obj k)).obj.obj (op V) → D.1.val.obj (op V) :=
      fun V b => D.2.d (X := op V) b
    ∃ i : D.1 ≅ (cokernel τ).obj M,
      ∀ (V : Chart (U.obj k)) (b : (Ring (U.obj k)).obj.obj (op V)),
        ((cokernel.π τ).app M).val.app (op V) (x V b) =
          i.hom.val.app (op V) (d V b) := by
  intro M τ x mr D d
  let z := (degreeRestriction_sheafDifferentialPair_iso_derivation t n).choose
  let w := (degreeRestriction_sheafDifferentialPair_iso_derivation t k).choose
  let Fpb := modulePullback (Ring (U.obj n)) (Ring (U.obj k))
    (EtMap (U.obj k) (U.obj n) (U.map φ))
  obtain ⟨i_pb, h_face⟩ := simplicialFace_differentialOnSections t φ
  obtain ⟨q, hw0, hex_d, hepi_d, hq_d⟩ :=
    relativeCokernelFactor (t.app n) (t.app k) (S.map φ) (U.map φ) (t.naturality φ) r j s hj hs hc h_face
  have hcok_d : IsColimit (CokernelCofork.ofπ q hw0) :=
    letI : Epi q := hepi_d
    hex_d.gIsCokernel
  let uSrc := i_pb.app (sheafDifferentialPair (EtMap (U.obj n) (S.obj n) (t.app n)).structureMap).1 ≪≫
    Fpb.mapIso z.symm
  have heq_d : i_pb.hom.app _ ≫ Fpb.map z.inv ≫ τ.app M ≫ w.hom =
      uSrc.hom ≫ τ.app M ≫ w.hom :=
    (Category.assoc (i_pb.hom.app _) (Fpb.map z.inv) (τ.app M ≫ w.hom)).symm
  have hw1 : (uSrc.hom ≫ τ.app M ≫ w.hom) ≫ q = 0 :=
    ((congrArg (fun m => m ≫ q) heq_d).symm).trans hw0
  have hcok1 : IsColimit (CokernelCofork.ofπ q hw1) :=
    CokernelCofork.isColimitOfIsColimitOfIff' hcok_d (uSrc.hom ≫ τ.app M ≫ w.hom)
      (fun _ ψ =>
        let hψ := congrArg (fun m => m ≫ ψ) heq_d
        ⟨fun h => hψ.symm.trans h, fun h => hψ.trans h⟩)
  obtain ⟨i, hi⟩ := relativeCokernelIso τ M uSrc w q hw1 hcok1
  refine ⟨i, fun V b => ?_⟩
  let y := (sheafDifferentialPair (EtMap (U.obj k) (S.obj k) (t.app k)).structureMap).2.d b
  have hval : ((w.hom ≫ q) ≫ i.hom).val.app (op V) (x V b) =
      i.hom.val.app (op V) (q.val.app (op V) (w.hom.val.app (op V)
        (w.inv.val.app (op V) y))) := rfl
  have hwin : w.hom.val.app (op V) (w.inv.val.app (op V) y) = y := by
    change (w.inv ≫ w.hom).val.app (op V) y = y
    rw [w.inv_hom_id]
    rfl
  have hi_pt : ((w.hom ≫ q) ≫ i.hom).val.app (op V) (x V b) =
      ((cokernel.π τ).app M).val.app (op V) (x V b) :=
    congrArg (fun m => m.val.app (op V) (x V b)) hi
  calc ((cokernel.π τ).app M).val.app (op V) (x V b)
      = ((w.hom ≫ q) ≫ i.hom).val.app (op V) (x V b) := hi_pt.symm
    _ = i.hom.val.app (op V) (q.val.app (op V) (w.hom.val.app (op V)
          (w.inv.val.app (op V) y))) := hval
    _ = i.hom.val.app (op V) (q.val.app (op V) y) :=
          congrArg (fun t => i.hom.val.app (op V) (q.val.app (op V) t)) hwin
    _ = i.hom.val.app (op V) (d V b) :=
          congrArg (fun t => i.hom.val.app (op V) t) (hq_d V b)

end HodgeAtoms.Stack
