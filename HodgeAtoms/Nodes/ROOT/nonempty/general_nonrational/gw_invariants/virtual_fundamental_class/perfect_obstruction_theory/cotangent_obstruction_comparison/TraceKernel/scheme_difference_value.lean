module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.etale_diagonal_generator
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.retraction_section
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.augmentation_generator
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.pullback_top_homology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.homologyToSingleAddEquiv.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.relative_cech_augmentation_pullback_face_cartesian.point_ext
public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Sheaf TauCeti.AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option hygiene false in
set_option quotPrecheck false in
local notation "StackDiagonal" p:max => relativeStackDiagonal.{u, u + 1} (C := Scheme.{u}) p
set_option hygiene false in
set_option quotPrecheck false in
local notation "Fst" q:max => TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q q
set_option hygiene false in
set_option quotPrecheck false in
local notation "Snd" q:max => TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q q

set_option quotPrecheck false in
local notation "Rep" T:max => (schemeStack T).toSchPseudofunctor

set_option quotPrecheck false in
local notation "SchemeDM" T:max =>
  algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)

set_option quotPrecheck false in
local notation "schemeMapToEtaleRingedTopos" i:max =>
  inducedEtaleRingedToposMorphism (schemeStackMap i) (SchemeDM _) (SchemeDM _)

set_option quotPrecheck false in
local notation "EtaleStructureMap" i:max => (schemeMapToEtaleRingedTopos i).structureMap

set_option hygiene false in
set_option quotPrecheck false in
local notation "ModuleSheaves" X:max =>
  SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing
    (StackInGroupoids.toSchPseudofunctor X)))

open CategoryTheory.Limits
open HodgeAtoms.Nodes.«def».c.square_zero_thickening


set_option backward.isDefEq.respectTransparency false in
/-- The scheme diagonal difference factors through ordinary differentials.
On open charts it sends a differential to the second lift minus the first. -/
theorem traceKernel_scheme_difference_value
    {Y : Scheme.{u}} {V : StackInGroupoids.{u}} (hV : IsDeligneMumford V)
    (q : StackInGroupoids.Hom (schemeStack Y) V) (hq : HasSeparatedUnramifiedDiagonal q)
    (hD : IsDeligneMumford (twoFibreProductStack q q))
    {T T' : Scheme.{u}} (i : T ⟶ T') (hi : IsSquareZeroThickening i)
    (t : Rep T ⟶ Rep Y)
    (k : Rep T' ⟶ (twoFibreProductStack q q).toSchPseudofunctor)
    (σ : t ≫ StackDiagonal q ≅ schemeStackMap i ≫ k)
    (M N : Rep T' ⟶ Rep Y) (em : k ≫ Fst q ≅ M) (en : k ≫ Snd q ≅ N)
    (ρ : t ≅ schemeStackMap i ≫ M) (τ : t ≅ schemeStackMap i ≫ N)
    (A : RelativeDmCotangentPresentation (X := schemeStack Y) (S := twoFibreProductStack q q) (StackDiagonal q))
    (B : RelativeDmCotangentPresentation (X := schemeStack T) (S := schemeStack T') (schemeStackMap i))
    [HasDerivedCategory.{u + 1} (ModuleSheaves (schemeStack Y))]
    [HasDerivedCategory.{u + 1} (ModuleSheaves (schemeStack T))] :
    let D := twoFibreProductStack q q
    let δ : StackInGroupoids.Hom (schemeStack Y) D := StackDiagonal q
    let hW : IsDeligneMumford (schemeStack Y) := SchemeDM Y
    let f := inducedEtaleRingedToposMorphism q hV hW
    let φ := f.structureMap
    let g := inducedEtaleRingedToposMorphism t hW (SchemeDM T)
    let I := schemeMapToEtaleRingedTopos i
    let Q := cotangentKernelInQuotientRing.{u+1} I.structureMap
    let hs := (squareZeroEtaleQuotient i hi).1
    let hz := (squareZeroEtaleQuotient i hi).2
    let m := (cotangentSquareZeroKernel_existsUnique I.structureMap hs hz).exists.choose
    let h₀ := (derivedPullbackTopHomology_isIso g (dmEtaleCotangentComplex q hW hV) 0
      (ringedToposCotangentComplex_isLE f)).choose
    let h₁ := (derivedPullbackTopHomology_isIso g (dmEtaleCotangentComplex δ hW hD) (-1)
      (dmEtaleDiagonalCotangent_isLE hW q hq hD)).choose
    let diff := derivedCotangentDifferenceTransport _ _ h₀ h₁
      (dmEtaleTestDiagonalHomologyIso hW hV q hq hD t) Q
      (dmSquareZeroCotangentMap hW hD i δ t k σ A B ≫
        (DerivedCategory.TStructure.t.truncGEπ (-1)).app (dmEtaleCotangentComplex (schemeStackMap i)
          (SchemeDM T) (SchemeDM T')) ≫ (cotangentSquareZeroQuotientTruncation I.structureMap hs hz).hom)
    let Ω := (sheafDifferentialPair φ).1
    let α := DerivedCategory.Q.map (cotangentDegreeZeroAugmentation_existsUnique φ).choose
    let G := ringedToposTotalLeftPullback _ _ g
    let P := inducedEtaleRingedToposMorphism M hW (SchemeDM T')
    let R := inducedEtaleRingedToposMorphism N hW (SchemeDM T')
    ∃ ψ : (modulePullback _ _ g).obj Ω ⟶ Q,
      diff = (G.map α ≫ ringedToposSinglePullbackComparison g 0 Ω) ≫
        (DerivedCategory.singleFunctor _ 0).map ψ ∧
      ∀ {Z U U'} (p : (g.geometric.L.obj
        ((presheafToSheaf _ (Type (u+1))).obj (yoneda.obj Z))).obj.obj (op U))
        (p₁ : (P.geometric.L.obj
          ((presheafToSheaf _ (Type (u+1))).obj (yoneda.obj Z))).obj.obj (op U'))
        (p₂ : (R.geometric.L.obj
          ((presheafToSheaf _ (Type (u+1))).obj (yoneda.obj Z))).obj.obj (op U'))
        (j : (I.geometric.L.obj
          ((presheafToSheaf _ (Type (u+1))).obj (yoneda.obj U'))).obj.obj (op U))
        (_ : IsSubterminal Z) (b : (structureSheafCommRing (Rep Y)).obj.obj (op Z)),
        (m.val.app (op U)).hom ((ψ.val.app (op U)).hom (modulePullbackPointValue g Ω p
          ((sheafDifferentialPair φ).2.d b))) =
          cotangentPulledBackRingSections I.geometric (𝟙 _) j
            (cotangentPulledBackRingSections R.geometric R.structureMap p₂ b) -
          cotangentPulledBackRingSections I.geometric (𝟙 _) j
            (cotangentPulledBackRingSections P.geometric P.structureMap p₁ b) := by
  intro D δ hW f φ g I Q hs hz m h₀ h₁ diff Ω α G P R
  let hL : (dmEtaleCotangentComplex q hW hV).IsLE 0 := ringedToposCotangentComplex_isLE f
  let P₀ := derivedPullbackTopHomologyIso g (dmEtaleCotangentComplex q hW hV) 0 hL
  let a := homologyToSingleAddEquiv _ 0 hL Ω α
  have ha : IsIso a := by
    dsimp only [a]
    rw [homologyToSingleAddEquiv_apply]
    have hα : IsIso ((DerivedCategory.homologyFunctor _ 0).map α) :=
      (cotangentDegreeZeroAugmentation_existsUnique φ).choose_spec.2.1
    infer_instance
  let v := P₀.inv ≫ homologyToSingleAddEquiv _ 0 h₀ Q diff
  let ψ := inv ((modulePullback _ _ g).map a) ≫ v
  have hv : (modulePullback _ _ g).map a ≫ ψ = v := IsIso.hom_inv_id_assoc _ _
  refine ⟨ψ, ?_, ?_⟩
  · apply (homologyToSingleAddEquiv _ 0 h₀ Q).injective
    erw [homologyToSingleAddEquiv_comp_single, homologyToSingleAddEquiv_pullback g 0 hL h₀ α,
      Category.assoc, hv]
    exact (P₀.hom_inv_id_assoc _).symm
  intro Z U U' p p₁ p₂ j hZ b
  obtain ⟨z, hz₀, hval⟩ := traceKernel_etale_diagonal_generator hW hV q hq hD i hi t k σ A B p b
  let idY : Rep Y ⟶ Rep Y := 𝟙 _
  let H := (twoFibreProduct_universal.{u,u+1,u,u+1} (C := Scheme.{u})
    q q (Rep Y)).1 idY idY (Iso.refl (idY ≫ q))
  have hm := traceKernel_retraction_section hD δ (Fst q) H.choose_spec.choose
    i t k σ M em ρ p p₁ j hZ b
  have hn := traceKernel_retraction_section hD δ (Snd q) H.choose_spec.choose_spec.choose
    i t k σ N en τ p p₂ j hZ b
  refine Eq.trans ?_ (hval.trans (congrArg₂ (· - ·) hn hm))
  have hd := traceKernel_augmentation_generator φ Z b hL z hz₀
  dsimp only at hd
  rw [← hd]
  erw [← modulePullbackPointValue_naturality g a p]
  dsimp only [ψ]
  have hv₂ := congrArg (fun f => (f.val.app (op U)).hom) hv
  erw [← hv₂]
  rfl

end HodgeAtoms.Stack
