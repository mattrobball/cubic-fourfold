module
import StacksFrontier.CategoryTheory.Sites.Topos.MorphismOfTopoi
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.scheme_differential.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_square3.module_square_underlying
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.base_change.composite.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.ordinary_scheme_degree_zero_base_change_section
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.ordinary_scheme_degree_zero_base_change_differential
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.nativeZariskiModuleLift_pushforward_map_app
public import StacksFrontier.CategoryTheory.Adjunction.MateFullyFaithfulTransport
import all HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.base_change.composite.api
import all HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.native_zariski_module_lift_pullback
public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.SchemeEtaleZariski HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false
local notation "SmallRing" X:arg => structureSheafCommRing (schemeStack X).toSchPseudofunctor
local notation "ε" => etaleZariskiRingedToposMorphism
local notation "S" => Spec (CommRingCat.of ℂ)
open CategoryTheory.Sheaf TopologicalSpace
local notation "ηg" g:arg => inducedEtaleRingedToposMorphism (schemeStackMap g)
  (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj _)) (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj _))
local notation "Zg" g:arg => zariskiLiftedRingedToposMorphism.{0,1} g
local notation "under" R:arg => (SheafOfModules.toSheaf (ringCatSheaf R) ⋙ sheafCompose _ (forget AddCommGrpCat.{1}))

/-- Cancel the native pullback isomorphism in the realization comparison. -/
theorem bigJFixed_square_cancel {X : Scheme.{0}} (g : X ⟶ X) (M : X.Modules)
    (N : SheafOfModules.{1} (ringCatSheaf (SmallRing X)))
    (E : (modulePullback _ _ (ε X)).obj ((nativeZariskiModuleLift X).obj M) ⟶ N)
    (D : (modulePullback _ _ (ηg g)).obj N ⟶ N)
    (e : (Scheme.Modules.pullback g).obj M ⟶ M)
    (he : (normalChartEtaleModulePullbackComparison g).hom.app M ≫
        (modulePullback _ _ (ηg g)).map E ≫ D = (normalChartEtaleModule X).map e ≫ E) :

    let A := nativeZariskiModuleLift X
    let F := modulePullback.{1} _ _ (ε X)
    let k := (modulePullback _ _ (ηg g)).map E ≫ D
    squareComparison (schemeEtaleZariskiRingedSquare g).choose (A.obj M) ≫ k =
      F.map ((nativeZariskiLift_pullback g).app M ≫ A.map e) ≫ E := by
    intro A F k
    rw [normalChartEtaleModulePullbackComparison_hom_app, Category.assoc] at he
    apply (cancel_epi (F.map ((asIso (nativeZariskiLift_pullback g)).inv.app M))).mp
    have hi : (asIso (nativeZariskiLift_pullback g)).inv.app M ≫
        (nativeZariskiLift_pullback g).app M = 𝟙 _ :=
      (asIso (nativeZariskiLift_pullback g)).inv_hom_id_app M
    rw [F.map_comp, Category.assoc, ← Category.assoc _ (F.map ((nativeZariskiLift_pullback g).app M)),
      ← F.map_comp, hi, F.map_id, Category.id_comp]
    exact he

/-- Transpose a map of the outer left adjoint followed by a morphism. -/
theorem bigJFixed_comp_adj {C B A : Type*} [Category C] [Category B] [Category A]
    {L : C ⥤ B} {R : B ⥤ C} {F : B ⥤ A} {G : A ⥤ B}
    (a : L ⊣ R) (b : F ⊣ G) {X : C} {Y : B} {Z : A}
    (e : L.obj X ⟶ Y) (d : F.obj Y ⟶ Z) :
    (a.comp b).homEquiv X Z (F.map e ≫ d) =
      a.homEquiv X Y e ≫ R.map (b.homEquiv Y Z d) := by
  rw [Stacks.Adjunction.comp_homEquiv_apply, Adjunction.homEquiv_naturality_left,
    Adjunction.homEquiv_naturality_right]

/-- Compute the Zariski side of the transposed square via the mate formula. -/
theorem bigJFixed_square_left {X : Scheme.{0}} (g : X ⟶ X) (M : X.Modules)
    (N : SheafOfModules.{1} (ringCatSheaf (SmallRing X)))
    (E : (modulePullback _ _ (ε X)).obj ((nativeZariskiModuleLift X).obj M) ⟶ N)
    (D : (modulePullback _ _ (ηg g)).obj N ⟶ N)
    (e : (Scheme.Modules.pullback g).obj M ⟶ M)
    (he : (normalChartEtaleModulePullbackComparison g).hom.app M ≫
        (modulePullback _ _ (ηg g)).map E ≫ D = (normalChartEtaleModule X).map e ≫ E) :
    let A := nativeZariskiModuleLift X
    let t := (modulePullbackDirectImageAdjunction _ _ (ε X)).homEquiv _ _ E
    let c := (Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _ e
    ((modulePullbackDirectImageAdjunction _ _ (Zg g)).comp
      (modulePullbackDirectImageAdjunction _ _ (ε X))).homEquiv (A.obj M) N
        (squareComparison (schemeEtaleZariskiRingedSquare g).choose (A.obj M) ≫
          (modulePullback _ _ (ηg g)).map E ≫ D) =
      (A.map c ≫ (nativeZariskiModuleLift_pushforward g).choose.hom.app M) ≫
        (moduleDirectImage (Zg g)).map t := by
  have h := bigJFixed_square_cancel g M N E D e he
  dsimp only at h ⊢
  rw [h, bigJFixed_comp_adj]
  have hm := Stacks.CategoryTheory.MateTransport.homEquiv_mateEquiv_symm_app_comp
    (Scheme.Modules.pullbackPushforwardAdjunction g)
    (modulePullbackDirectImageAdjunction _ _ (Zg g))
    (nativeZariskiModuleLift_pushforward g).choose.hom M e
  dsimp only [nativeZariskiLift_pullback]
  rw [hm]

/-- The transpose of the comparison through the two sites, expressed using the
native scheme adjunction and the direct-image isomorphism of the square. -/
theorem bigJFixed_square_transpose {X : Scheme.{0}} (g : X ⟶ X) (M : X.Modules)
    (N : SheafOfModules.{1} (ringCatSheaf (SmallRing X)))
    (E : (modulePullback _ _ (ε X)).obj ((nativeZariskiModuleLift X).obj M) ⟶ N)
    (D : (modulePullback _ _ (ηg g)).obj N ⟶ N)
    (e : (Scheme.Modules.pullback g).obj M ⟶ M)
    (he : (normalChartEtaleModulePullbackComparison g).hom.app M ≫
        (modulePullback _ _ (ηg g)).map E ≫ D = (normalChartEtaleModule X).map e ≫ E) :
    let A := nativeZariskiModuleLift X
    let U := under (zariskiLiftedCommRingSheaf.{0,1} X).1
    let W := under (SmallRing X)
    let t := (modulePullbackDirectImageAdjunction _ _ (ε X)).homEquiv _ _ E
    let c := (Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _ e
    let m := (modulePullbackDirectImageAdjunction _ _ (ηg g)).homEquiv _ _ D
    U.map ((A.map c ≫ (nativeZariskiModuleLift_pushforward g).choose.hom.app M) ≫
      (moduleDirectImage (Zg g)).map t) ≫
        (eqToIso (moduleDirectImage_comp_underlying (Zg g))).hom.app ((moduleDirectImage (ε X)).obj N) ≫
        (Zg g).geometric.R.map ((eqToIso (moduleDirectImage_comp_underlying (ε X))).hom.app N) =
      U.map (t ≫ (moduleDirectImage (ε X)).map m) ≫
        (eqToIso (moduleDirectImage_comp_underlying (ε X))).hom.app ((moduleDirectImage (ηg g)).obj N) ≫
        (ε X).geometric.R.map ((eqToIso (moduleDirectImage_comp_underlying (ηg g))).hom.app N) ≫
        (schemeEtaleZariskiRingedSquare g).choose.toGeometricIso.beta.inv.app (W.obj N) := by
  have hl := bigJFixed_square_left g M N E D e he
  have hr := bigJFixed_comp_adj (modulePullbackDirectImageAdjunction _ _ (ε X))
    (modulePullbackDirectImageAdjunction _ _ (ηg g)) E D
  dsimp only at hl ⊢
  rw [← hl, ← hr]
  dsimp only [squareComparison]
  have q := modulePullback_square_transpose_underlying (Zg g) (ε X) (ε X) (ηg g)
    (schemeEtaleZariskiRingedSquare g).choose ((nativeZariskiModuleLift X).obj M) N
    ((modulePullback _ _ (ηg g)).map E ≫ D)
  with_reducible exact q

end HodgeAtoms
