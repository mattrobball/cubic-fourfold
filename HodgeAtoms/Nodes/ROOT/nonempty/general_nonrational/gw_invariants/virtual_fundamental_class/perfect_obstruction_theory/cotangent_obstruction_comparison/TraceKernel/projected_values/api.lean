module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.direct_boundary.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.factored_differential.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.chart_conormal_degree_one.truncation_base_change
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_cochain_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.direct_values.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.square_zero_algebra
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.projected_evaluation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.restriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.transport_projected_evaluation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.cotangent_pulled_back_sections_comp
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
theorem traceKernel_projected_values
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
    (f : Stacks.MorphismOfTopoi (Sheaf J (Type (u+1))) (Sheaf K (Type (u+1))))
    {R O₀ : Sheaf K CommRingCat.{u+1}} (ψ : R ⟶ O₀)
    [HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf O₀))]
    (hflat : _root_.Flat.{u+1} O₀ (sheafDifferentialPair ψ).1)
    (hz : IsZero ((Stacks.SheafOfModules.naiveCotangentComplex.{u+1,u+1,u+1,u+1} K R O₀ ψ).homology (-1))) :
    let A := f.inverseImageRing.obj R
    let B := f.inverseImageRing.obj O₀
    let a := f.inverseImageRing.map ψ
    ∀ {S : Sheaf J CommRingCat.{u+1}} (u₀ : B ⟶ S)
      [HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf B))]
      [HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf S))]
      {T : Sheaf J CommRingCat.{u+1}} (φ : T ⟶ S)
      (_hs : Sheaf.IsLocallySurjective φ) (_hq : cotangentStructureKernelSquareZero φ)
      (base : A ⟶ T) (_hb : base ≫ φ = a ≫ u₀)
      {e' : (DerivedCategory.TStructure.t.truncGE (-1)).obj
        (DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap φ)) ≅
        ((DerivedCategory.singleFunctor _ 0).obj (cotangentKernelInQuotientRing φ))⟦(1 : ℤ)⟧}
      (_ : isCotangentConormalTruncation φ e'),
    ∀ (p : RingedToposMorphism O₀ S)
      (c : (ringedInverseImage p.geometric).obj R ⟶ A)
      (b : (ringedInverseImage p.geometric).obj O₀ ⟶ B)
      [IsIso c] [IsIso b]
      (_ : (ringedInverseImage p.geometric).map ψ ≫ b = c ≫ a)
      (_ : b ≫ u₀ = p.structureMap)
      (l : (ringedInverseImage p.geometric).obj R ⟶ T)
      (_ : l = c ≫ base)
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
  refine fun {S} u₀ hB hS {T} φ hs hq base hb {e'} he' p c b ic ib hg hu l hl hp => ?_
  let := hB
  let := hS
  let := ic
  let := ib
  let a := f.inverseImageRing.map ψ
  let M := cotangentKernelInQuotientRing φ
  refine (traceKernel_squareZero_algebraExtension φ hs hq).elim fun m h =>
    h.elim fun sq h => h.elim fun hz₀ h => h.elim fun hu₀ ht => ?_
  let Q : AlgebraExtension (a ≫ u₀) M := ⟨T,φ,hs,sq,base,hb,m,hz₀,hu₀⟩
  have hn := ht (a ≫ u₀) base hb
  refine (fibreSheaf_algebraExtension a u₀ Q).elim fun E h => h.elim fun k hk => ?_
  have hv := traceKernel_direct_values f ψ hflat hz u₀ Q E k hk.2.2.1 hk.1 hk.2.1
    he' (𝟙 _) hn p c b hg hu l hl hp
  refine hv.elim fun U h => h.elim fun i h => h.elim fun q h => h.elim fun h₁ h =>
    h.elim fun hD h => h.2.elim fun e he => he.elim fun w hw =>
    hw.2.2.elim fun D hD' => ⟨U,i,q,h₁,hD,?_,
      fun L x => e L ((sheafDifferentialPair a).2.d (b.hom.app L x)),?_,?_⟩
  · have hid := (DerivedCategory.singleFunctor (SheafOfModules.{u+1} (ringCatSheaf S)) (-1)).map_id M
    exact Eq.trans (congrArg (fun y => ringedToposCotangentMap ψ φ p l hp ≫ y)
      ((Category.comp_id (conormalTruncationMap e')).symm.trans
        (congrArg (fun z => conormalTruncationMap e' ≫ z) hid.symm))) h.1
  · intro Z L t x
    have hcomp := cotangentPulledBackRingSections_comp p.geometric (𝟙 _) b Z L t x
    rw [Category.id_comp] at hcomp
    exact (congrArg (fun y => e (op L) ((sheafDifferentialPair a).2.d y)) hcomp.symm).trans (hw.1 t x)
  have hv' := traceKernel_projected_evaluation a u₀ Q E k hk.1 hk.2.1 hk.2.2.1 hk.2.2.2
    i q e w hw.2.1 D hD'
  have hv'' := traceKernel_transport_projected_evaluation ((ringedInverseImage p.geometric).map ψ)
    a u₀ φ base (asIso b) (asIso c) hg i q (fun L m => Q.incl (U := L) m)
    (fun L x => e L ((sheafDifferentialPair a).2.d x)) hv'
  refine hv''.elim fun d hd => ⟨d,?_⟩
  intro V₀ h₁ h₂ h₃ F s hs' ha
  rw [← hu] at hs'
  rw [hl] at ha
  refine (hd V₀ s hs' ha).elim fun t ht => ⟨t,ht.1,?_⟩
  intro W x L
  refine ⟨(ht.2 W x).1, fun y r hr => (ht.2 W x).2 y _ (hr.trans (hn L.unop r).symm)⟩

end HodgeAtoms.Stack
