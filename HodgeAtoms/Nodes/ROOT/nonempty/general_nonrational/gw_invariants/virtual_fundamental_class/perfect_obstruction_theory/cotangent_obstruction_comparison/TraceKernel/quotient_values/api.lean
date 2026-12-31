module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.direct_boundary.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.factored_differential.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.chart_conormal_degree_one.truncation_base_change
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_cochain_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.projected_values.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.inverse_image_ring.api
import StacksFrontier.Homology.DerivedCategory.LocallySmall
public section

open CategoryTheory CategoryTheory.Sheaf CategoryTheory.Limits Opposite Simplicial
open TauCeti.SheafOfModules (ringCatSheaf)
open Stacks.CategoryTheory.Sheaf

namespace HodgeAtoms.Stack

open Stacks.AlgebraicGeometry (RingedSite RingedToposHom)
open Stacks.Deformation.ToposThickening.RingedToposExtensionProblem
open Stacks.Sheaves.ToposPushforward (inverseImageCommRingFunctor)
universe u v w z

open Stacks.Deformation

open Stacks.Sites.FreeAlgebra Stacks.Sites.Conormal
open Stacks.Deformation.AlgebraExtension
open Stacks.SheafOfModules (presentation presentationConormalSequence)

open Stacks.Sheaves.ToposPushforward (commRingImageAdjunction)

attribute [-instance] Stacks.CategoryTheory.Sheaf.hasSheafifyType in
set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
/-- On a square identified with the inverse image of a flat cotangent
presentation, chart splittings evaluate on the direct pullback generators. -/
theorem traceKernel_quotient_values
    {C : Type (u+1)} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat.{u+1} RingCat.{u+1})]
    [HasWeakSheafify J CommRingCat.{u+1}] [J.WEqualsLocallyBijective CommRingCat.{u+1}]
    [HasSheafify J AddCommGrpCat.{u+1}] [J.WEqualsLocallyBijective AddCommGrpCat.{u+1}]
    [J.HasSheafCompose (forget AddCommGrpCat.{u+1})] [J.HasSheafCompose (forget RingCat.{u+1})]
    [J.HasSheafCompose (forget CommRingCat.{u+1})]
    {D : Type (u+1)} [SmallCategory D] {K : GrothendieckTopology D}
    [K.HasSheafCompose (forget₂ CommRingCat.{u+1} RingCat.{u+1})]
    [HasWeakSheafify K CommRingCat.{u+1}]
    [HasSheafify K AddCommGrpCat.{u+1}] [K.WEqualsLocallyBijective AddCommGrpCat.{u+1}]
    [K.HasSheafCompose (forget AddCommGrpCat.{u+1})] [K.HasSheafCompose (forget RingCat.{u+1})]
    {R O₀ : Sheaf K CommRingCat.{u+1}} (ψ : R ⟶ O₀)
    [HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf O₀))]
    (hflat : _root_.Flat.{u+1} O₀ (sheafDifferentialPair ψ).1)
    (hz : IsZero ((Stacks.SheafOfModules.naiveCotangentComplex.{u+1,u+1,u+1,u+1} K R O₀ ψ).homology (-1)))
    {S : Sheaf J CommRingCat.{u+1}}
      [HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf S))]
      {T : Sheaf J CommRingCat.{u+1}} (φ : T ⟶ S)
      (hs : Sheaf.IsLocallySurjective φ) (hq : cotangentStructureKernelSquareZero φ)
      {e' : (DerivedCategory.TStructure.t.truncGE (-1)).obj
        (DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap φ)) ≅
        ((DerivedCategory.singleFunctor _ 0).obj (cotangentKernelInQuotientRing φ))⟦(1 : ℤ)⟧}
      (he' : isCotangentConormalTruncation φ e') :
    ∀ (p : RingedToposMorphism O₀ S)
      (l : (ringedInverseImage p.geometric).obj R ⟶ T)
      (hp : (ringedInverseImage p.geometric).map ψ ≫ p.structureMap = l ≫ φ),
    let M := cotangentKernelInQuotientRing φ
    let Ω := (sheafDifferentialPair ψ).1
    let V := (modulePullback O₀ S p).obj Ω
    let α := DerivedCategory.Q.map (cotangentDegreeZeroAugmentation_existsUnique ψ).choose
      ∃ (U : SheafOfModules.{u+1} (ringCatSheaf S))
        (i' : M ⟶ U) (q : U ⟶ V) (h₁ : i' ≫ q = 0)
        (hD : (ShortComplex.mk i' q h₁).ShortExact),
      ringedToposCotangentMap ψ φ p l hp ≫ conormalTruncationMap e' =
        -(((ringedToposTotalLeftPullback O₀ S p).map α ≫ ringedToposSinglePullbackComparison p 0 Ω) ≫
          hD.singleδ ≫ ((DerivedCategory.singleFunctors _).shiftIso 1 (-1) 0 (by decide)).hom.app M) ∧
    let B₀ := (ringedInverseImage p.geometric).obj O₀
    ∃ (e₀ : ∀ L : Cᵒᵖ, B₀.obj.obj L → V.val.obj L),
      (∀ {Z : D} {L : C}
        (t : (p.geometric.L.obj
          ((presheafToSheaf K (Type (u+1))).obj (yoneda.obj Z))).obj.obj (op L))
        (x : O₀.obj.obj (op Z)),
        e₀ (op L) (cotangentPulledBackRingSections p.geometric (𝟙 _) t x) =
          modulePullbackPointValue p Ω t ((sheafDifferentialPair ψ).2.d x)) ∧
    ∃ d : ∀ L : Cᵒᵖ, B₀.obj.obj L → T.obj.obj L → U.val.obj L,
      ∀ (V₀ : C) [HasWeakSheafify (J.over V₀) AddCommGrpCat.{u+1}]
        [(J.over V₀).WEqualsLocallyBijective AddCommGrpCat.{u+1}]
        [(J.over V₀).HasSheafCompose (forget₂ CommRingCat.{u+1} RingCat.{u+1})],
    let F := J.overPullback CommRingCat.{u+1} V₀
    ∀ (s : F.obj B₀ ⟶ F.obj T),
    s ≫ F.map φ = F.map p.structureMap → F.map ((ringedInverseImage p.geometric).map ψ) ≫ s = F.map l →
    ∃ t : V.over V₀ ⟶ U.over V₀, t ≫ q.over V₀ = 𝟙 _ ∧
      ∀ (W : (Over V₀)ᵒᵖ) (x : B₀.obj.obj ((Over.forget V₀).op.obj W)),
        let L := (Over.forget V₀).op.obj W
        (t.val.app W).hom (e₀ L x) = d L x (s.hom.app W x) ∧
        ∀ (y : T.obj.obj L) (r : (cotangentKernelInSourceRing φ).val.obj L),
          @Sub.sub (T.obj.obj L) _ y (s.hom.app W x) = cotangentKernelSectionValue φ r →
          d L x y - d L x (s.hom.app W x) =
            (i'.val.app L).hom (cotangentKernelSectionClass φ r) := by
  refine fun p l hp => ?_
  refine (traceKernel_inverse_image_ring p.geometric ψ).elim fun f h =>
    h.elim fun c h => h.elim fun b hg => ?_
  let B := f.inverseImageRing.obj O₀
  let : HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf B)) :=
    Stacks.SheafOfModules.hasDerivedCategory (ringCatSheaf B)
  let u₀ := b.inv ≫ p.structureMap
  let base := c.inv ≫ l
  have hu : b.hom ≫ u₀ = p.structureMap := b.hom_inv_id_assoc _
  have hl : l = c.hom ≫ base := (c.hom_inv_id_assoc _).symm
  have hb : base ≫ φ = f.inverseImageRing.map ψ ≫ u₀ := by
    apply (cancel_epi c.hom).mp
    rw [← Category.assoc, ← hl, ← Category.assoc, ← hg, Category.assoc, hu, hp]
  exact traceKernel_projected_values f ψ hflat hz u₀ φ hs hq base hb he'
    p c.hom b.hom hg hu l hl hp

end HodgeAtoms.Stack
