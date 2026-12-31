module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.scheme_open_difference
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.identity_coefficient

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.etale_diagonal_generator
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.retraction_section
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.augmentation_generator
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.pullback_top_homology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.homologyToSingleAddEquiv.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.relative_cech_augmentation_pullback_face_cartesian.point_ext
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.kernel_section_eq
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.change_ideal_coefficients.open_values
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


open HodgeAtoms.SchemeEtaleZariski
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
local notation "Jet" T:max => etaleTopology (StackInGroupoids.toSchPseudofunctor (schemeStack T))

set_option quotPrecheck false in
local notation "Morph" i:max =>
  inducedEtaleRingedToposMorphism (schemeStackMap i) (SchemeDM _) (SchemeDM _)

set_option quotPrecheck false in
local notation "Struct" T:max => structureSheafCommRing (schemeStack T).toSchPseudofunctor

local notation "OpenAt" P:arg W:arg =>
  let Y := (schemeStack P).toSchPseudofunctor
  let chart := ((schemeEtaleComparisonFunctor P).obj (Scheme.Etale.mk (𝟙 P))).object
  (zariskiRestrictionSiteFunctor Y P chart.v chart.isEtale).obj W

local notation "TopValue" P:arg z:arg =>
  ((moduleDirectImageRingMap (etaleZariskiRingedToposMorphism P)).hom.app
    (op (AsSmall.equiv.functor.obj (⊤ : (P).Opens)))).hom (ULift.up z)

section
universe w

variable {C D : Type w} [SmallCategory.{w} C] [SmallCategory.{w} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  {A : Sheaf J CommRingCat.{w}} {B : Sheaf K CommRingCat.{w}}
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf A))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B))]

theorem traceKernel_cancel_single_pullback (g : Sheaf.RingedToposMorphism A B)
    {L : DerivedCategory (SheafOfModules.{w} (ringCatSheaf A))} (hL : L.IsLE 0)
    (hF : ((ringedToposTotalLeftPullback A B g).obj L).IsLE 0)
    {N : SheafOfModules.{w} (ringCatSheaf A)}
    (α : L ⟶ (DerivedCategory.singleFunctor _ 0).obj N)
    (hα : IsIso ((DerivedCategory.homologyFunctor _ 0).map α))
    {Q : SheafOfModules.{w} (ringCatSheaf B)}
    (ψ θ : (modulePullback A B g).obj N ⟶ Q) (c : Q ⟶ Q)
    {d : (ringedToposTotalLeftPullback A B g).obj L ⟶ (DerivedCategory.singleFunctor _ 0).obj Q}
    (hψ : d = ((ringedToposTotalLeftPullback A B g).map α ≫ ringedToposSinglePullbackComparison g 0 N) ≫
        (DerivedCategory.singleFunctor _ 0).map ψ)
    (hθ : d ≫ (DerivedCategory.singleFunctor _ 0).map c =
        ((ringedToposTotalLeftPullback A B g).map α ≫ ringedToposSinglePullbackComparison g 0 N) ≫
          (DerivedCategory.singleFunctor _ 0).map θ) : ψ ≫ c = θ := by
  let a := homologyToSingleAddEquiv _ 0 hL N α
  have ha : IsIso a := by
    dsimp only [a]
    rw [homologyToSingleAddEquiv_apply]
    infer_instance
  have hh := congrArg (homologyToSingleAddEquiv _ 0 hF Q) hθ
  rw [hψ, Category.assoc, ← Functor.map_comp] at hh
  erw [homologyToSingleAddEquiv_comp_single, homologyToSingleAddEquiv_comp_single,
    homologyToSingleAddEquiv_pullback g 0 hL hF α] at hh
  exact (cancel_epi ((derivedPullbackTopHomologyIso g L 0 hL).hom ≫ (modulePullback _ _ g).map a)).mp hh

end

theorem traceKernel_scheme_pointwise_of_map
    {Y : Scheme.{u}} {V : StackInGroupoids.{u}} (hV : IsDeligneMumford V)
    (q : StackInGroupoids.Hom (schemeStack Y) V) (hq : HasSeparatedUnramifiedDiagonal q)
    (hD : IsDeligneMumford (twoFibreProductStack q q))
    {T T' : Scheme.{u}} (i : T ⟶ T') (hi : IsSquareZeroThickening i)
    (t : Rep T ⟶ Rep Y)
    (k : Rep T' ⟶ (twoFibreProductStack q q).toSchPseudofunctor)
    (σ : t ≫ StackDiagonal q ≅ schemeStackMap i ≫ k)
    (g₁ g₂ : T' ⟶ Y) (em : k ≫ Fst q ≅ schemeStackMap g₁) (en : k ≫ Snd q ≅ schemeStackMap g₂)
    (ρ : t ≅ schemeStackMap i ≫ schemeStackMap g₁) (τ : t ≅ schemeStackMap i ≫ schemeStackMap g₂)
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
    let P := inducedEtaleRingedToposMorphism (schemeStackMap g₁) hW (SchemeDM T')
    let R := inducedEtaleRingedToposMorphism (schemeStackMap g₂) hW (SchemeDM T')
    let change := squareZeroIdealChangeMap hi hi (Category.comp_id i)
    ∀ (θ : (modulePullback _ _ g).obj Ω ⟶ Q),
      diff ≫ (DerivedCategory.singleFunctor _ 0).map change =
        (G.map α ≫ ringedToposSinglePullbackComparison g 0 Ω) ≫
          (DerivedCategory.singleFunctor _ 0).map θ →
      ∀ (W : Y.Opens) (x : Γ(Y,W)) (_hg : ⊤ ≤ g₁ ⁻¹ᵁ W) (_hk : ⊤ ≤ g₂ ⁻¹ᵁ W),
      let Z := OpenAt Y W
      let U := OpenAt T ⊤
      let U' := OpenAt T' ⊤
      let j := (exists_chartPullbackPoint i ⊤).choose
      let εY := etaleZariskiRingedToposMorphism Y
      let ringMapY := (Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction
        εY.geometric).homEquiv _ _ εY.structureMap
      let b := ((Sheaf.moduleDirectImageRingMap εY).hom.app
        (op (AsSmall.equiv.functor.obj W))).hom (ULift.up x)
      ∀ (p : (g.geometric.L.obj
        ((presheafToSheaf _ (Type (u+1))).obj (yoneda.obj Z))).obj.obj (op U))
        (p₁ : (P.geometric.L.obj
          ((presheafToSheaf _ (Type (u+1))).obj (yoneda.obj Z))).obj.obj (op U'))
        (p₂ : (R.geometric.L.obj
          ((presheafToSheaf _ (Type (u+1))).obj (yoneda.obj Z))).obj.obj (op U')),
        (m.val.app (op U)).hom ((θ.val.app (op U)).hom (modulePullbackPointValue g Ω p
          ((sheafDifferentialPair φ).2.d
            (ringMapY.hom.app (op (AsSmall.equiv.functor.obj W)) (ULift.up x))))) =
          cotangentPulledBackRingSections I.geometric (𝟙 _) j
            (cotangentPulledBackRingSections R.geometric R.structureMap p₂ b) -
          cotangentPulledBackRingSections I.geometric (𝟙 _) j
            (cotangentPulledBackRingSections P.geometric P.structureMap p₁ b) := by
  refine fun θ hθ => ?_
  obtain ⟨ψ, hψ, hv⟩ := traceKernel_scheme_open_difference hV q hq hD i hi t k σ
    (schemeStackMap g₁) (schemeStackMap g₂) em en ρ τ A B
  let f := inducedEtaleRingedToposMorphism q hV (SchemeDM Y)
  let g := inducedEtaleRingedToposMorphism t (SchemeDM Y) (SchemeDM T)
  have he := traceKernel_cancel_single_pullback g (ringedToposCotangentComplex_isLE f)
    (derivedPullbackTopHomology_isIso g _ 0 (ringedToposCotangentComplex_isLE f)).choose
    (DerivedCategory.Q.map (cotangentDegreeZeroAugmentation_existsUnique f.structureMap).choose)
    (cotangentDegreeZeroAugmentation_existsUnique f.structureMap).choose_spec.2.1 ψ θ
    (squareZeroIdealChangeMap hi hi (Category.comp_id i)) hψ hθ
  subst θ
  refine fun W x hg hk p p₁ p₂ => ?_
  let j := (exists_chartPullbackPoint i ⊤).choose
  let m := (cotangentSquareZeroKernel_existsUnique (Morph i).structureMap
      (squareZeroEtaleQuotient i hi).1 (squareZeroEtaleQuotient i hi).2).exists.choose
  let s := g₂.appLE W ⊤ hk x - g₁.appLE W ⊤ hg x
  obtain ⟨p₃,p₄,heq⟩ := traceKernel_chart_ring_difference g₁ g₂ W hg hk x s
    (by dsimp only [s]; abel)
  have hx := hv W x p p₃ p₄
  rw [← map_sub, heq] at hx
  have hi' := traceKernel_identity_coefficient hi j s _ hx
  exact (congrArg (m.val.app (op (OpenAt T ⊤))).hom hi').trans (hv W x p p₁ p₂)

end HodgeAtoms.Stack
