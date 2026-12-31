module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.smooth_relative_cotangent_on_cech_public.smoothRelativeCotangentOnCech
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_over
public import HodgeAtoms.Nodes.Concepts.smooth_atlas_lift_public.IsSmoothAtlasLift
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.simplicial_degree_module_restriction

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.face_cartesian_closure
public import Mathlib.Algebra.Homology.Embedding.CochainComplex

public import HodgeAtoms.Nodes.Concepts.simplicial_lisse_module_extension
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.Concepts.dm_relative_differential_on_sections

public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.face_smooth_mono
import HodgeAtoms.Nodes.Concepts.dm_relative_differential_on_square
import HodgeAtoms.Nodes.Concepts.dm_relative_differential_chain_rule
import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.relative_differential_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.coarse_moduli_pushforward_principal_divisor.comparison_exists_unique.pullback_exists

public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.face_relative_quotient
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.face_diagonal_mono
import HodgeAtoms.Nodes.Concepts.smooth_relative_cotangent_pullback_to_dm.simplicial_smooth_cotangent
public noncomputable section

open CategoryTheory.Limits
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

local notation "SchemeMap" k:arg => HodgeAtoms.Stack.ofPresheafHom (yoneda.map k)


local notation "SpaceMap" f:arg =>
  HodgeAtoms.Stack.ofPresheafHom
    (InducedCategory.Hom.hom f : AlgSpace.toPresheaf.obj _ ⟶ AlgSpace.toPresheaf.obj _)

local notation "Ring" X:arg => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (ofAlgSpace X))
local notation "EtMap" X:arg Y:arg b:arg =>
  inducedEtaleRingedToposMorphism (SpaceMap b)
    (algebraicSpace_isDeligneMumford Y) (algebraicSpace_isDeligneMumford X)

/-- Flatness of the differential sheaf of a smooth map on the small étale site. -/
theorem algSpace_smooth_differentials_flat {X Y : AlgSpace.{u}} (r : X ⟶ Y)
    (hr : smoothSpaceHom r) :
    _root_.Flat.{u+1} (Ring X) (sheafDifferentialPair (EtMap X Y r).structureMap).1 := by
  let instX := smallEtaleHasDerivedCategory (ofAlgSpace X)
  exact (algSpace_smooth_cotangent_comparison r hr).2

/-- An inclusion with flat target and flat quotient stays monic on the small étale site. -/
theorem modulePullback_mono_of_exact_epi {X T : AlgSpace.{u}} (b : T ⟶ X)
    {A B C : SheafOfModules.{u+1} (ringCatSheaf (Ring X))}
    (a : A ⟶ B) (q : B ⟶ C) (w : a ≫ q = 0)
    (he : (ShortComplex.mk a q w).Exact) (ha : Mono a) (hq : Epi q)
    (hB : _root_.Flat.{u+1} (Ring X) B) (hC : _root_.Flat.{u+1} (Ring X) C) :
    Mono ((Sheaf.modulePullback (Ring X) (Ring T) (EtMap T X b)).map a) := by
  have hsc : (ShortComplex.mk a q w).ShortExact := ShortComplex.ShortExact.mk' he ha hq
  exact Sheaf.modulePullback_mono_of_flat_cokernel (Ring X) (Ring T) (EtMap T X b)
    (ShortComplex.mk a q w) hsc hB hC

/-- Pulling the transitivity inclusion back along an arbitrary map
preserves injectivity if the first map and its composite are smooth. -/
theorem algSpaceEtaleDifferentials_pullbackMono
    {X Y Z T : AlgSpace.{u}} (r : X ⟶ Y) (s : Y ⟶ Z) (b : T ⟶ X)
    (hr : smoothSpaceHom r) (hp : smoothSpaceHom (r ≫ s))
    {a} (ha : DmRelativeDifferentialOnSections (algebraicSpace_isDeligneMumford Z)
      (algebraicSpace_isDeligneMumford Y) (algebraicSpace_isDeligneMumford Z)
      (algebraicSpace_isDeligneMumford X)
      (SpaceMap s) (SpaceMap (r ≫ s)) (SpaceMap r) a) (hma : Mono a) :
    Mono ((Sheaf.modulePullback _ _ (inducedEtaleRingedToposMorphism (SpaceMap b)
      (algebraicSpace_isDeligneMumford X) (algebraicSpace_isDeligneMumford T))).map a) := by
  obtain ⟨q, w, hq, hepi⟩ := algSpaceEtaleDifferentials_relativeQuotient r s ha
  exact modulePullback_mono_of_exact_epi b a q w hq hma hepi
    (algSpace_smooth_differentials_flat (r ≫ s) hp) (algSpace_smooth_differentials_flat r hr)

/-- In a commutative square of algebraic spaces with smooth comparison
to the fibre product, the map of relative differentials remains monic under pullback if the composite is smooth. -/
theorem pullback_mono_of_smooth_cartesian_factor
    {X Y X' Y' P : AlgSpace.{u}} (p : Y ⟶ X) (p' : Y' ⟶ X')
    (f : X' ⟶ X) (g : Y' ⟶ Y) (h : g ≫ p = p' ≫ f)
    (r : Y' ⟶ P) (j : P ⟶ Y) (s : P ⟶ X')
    (hj : r ≫ j = g) (hs : r ≫ s = p') (hr : smoothSpaceHom r)
    (hc : @IsTwoCartesian (ofAlgSpace P) (ofAlgSpace Y) (ofAlgSpace X') (ofAlgSpace X)
        (SpaceMap j) (SpaceMap s) (SpaceMap p) (SpaceMap f))
    (hp : smoothSpaceHom p') {T : AlgSpace.{u}} (b : T ⟶ Y')
    {d} (hd : DmRelativeDifferentialOnSections (algebraicSpace_isDeligneMumford X)
      (algebraicSpace_isDeligneMumford Y) (algebraicSpace_isDeligneMumford X')
      (algebraicSpace_isDeligneMumford Y') (SpaceMap p) (SpaceMap p') (SpaceMap g) d) :
    Mono ((Sheaf.modulePullback _ _ (inducedEtaleRingedToposMorphism (SpaceMap b)
      (algebraicSpace_isDeligneMumford Y') (algebraicSpace_isDeligneMumford T))).map d) := by
  subst g p'
  obtain ⟨a, ha, hma⟩ := algSpaceEtaleDifferentials_smoothMono r s hr
  obtain ⟨e, he, _⟩ := dmRelativeDifferentialBaseChange
    (algebraicSpace_isDeligneMumford X) (algebraicSpace_isDeligneMumford Y)
    (algebraicSpace_isDeligneMumford X') (algebraicSpace_isDeligneMumford P)
    (SpaceMap p) (SpaceMap s) (SpaceMap f) (SpaceMap j) hc
  have H := dmRelativeDifferentialChainRule _ _ _ _ _ _ _ _ _ _ _ ha he
  have hcomp : SpaceMap (r ≫ j) = (SpaceMap r).vcomp (SpaceMap j) :=
    ofPresheafHom_comp_algSpace (A := Y') (B := P) (C := Y) r.hom j.hom
  have hc' : (SpaceMap (r ≫ j)).vcomp (SpaceMap p) =
      (SpaceMap (r ≫ s)).vcomp (SpaceMap f) := by
    rw [← ofPresheafHom_comp_algSpace (A := Y') (B := Y) (C := X),
      ← ofPresheafHom_comp_algSpace (A := Y') (B := X') (C := X)]
    exact congrArg (fun m : Y' ⟶ X => SpaceMap m) h
  have hu := dmRelativeDifferentialOnSquare
    (algebraicSpace_isDeligneMumford X) (algebraicSpace_isDeligneMumford Y)
    (algebraicSpace_isDeligneMumford X') (algebraicSpace_isDeligneMumford Y')
    (SpaceMap p) (SpaceMap (r ≫ s)) (SpaceMap (r ≫ j)) (SpaceMap f) (eqToIso hc')
  rw [hcomp] at hu
  revert d
  rw [hcomp]
  intro d hd
  rw [hu.unique hd H]
  let i := dmModulePullbackComp (SpaceMap r) (SpaceMap j)
    (algebraicSpace_isDeligneMumford Y') (algebraicSpace_isDeligneMumford P)
    (algebraicSpace_isDeligneMumford Y)
  let Ω := (sheafDifferentialPair (inducedEtaleRingedToposMorphism (SpaceMap p)
    (algebraicSpace_isDeligneMumford X) (algebraicSpace_isDeligneMumford Y)).structureMap).1
  let F := dmModulePullback (SpaceMap r) (algebraicSpace_isDeligneMumford P)
    (algebraicSpace_isDeligneMumford Y')
  let G := Sheaf.modulePullback.{u+1} _ _ (inducedEtaleRingedToposMorphism (SpaceMap b)
    (algebraicSpace_isDeligneMumford Y') (algebraicSpace_isDeligneMumford T))
  have hGa := algSpaceEtaleDifferentials_pullbackMono r s b hr hp ha hma
  have aux {C D : Type (u + 2)} [Category.{u + 1} C] [Category.{u + 1} D]
      (H : C ⥤ D) {A B X E : C} (u : A ≅ B) (v : B ≅ X)
      (a : X ⟶ E) (h : Mono (H.map a)) : Mono (H.map (u.hom ≫ v.hom ≫ a)) := by
    rw [Functor.map_comp, Functor.map_comp]
    infer_instance
  exact aux G (i.symm.app Ω) (F.mapIso e) a hGa

end HodgeAtoms.Stack
