module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».chow.stack_points_scheme
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.points_map_mk
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_embedding
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order.open_substack_of_open
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.child4
import TauCeti.AlgebraicGeometry.IdealSheaf.Section
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator_public.evaluationProductMorphism
public import Mathlib.Data.Fintype.WithTopBot
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.Topology.Filter
public import Mathlib.Topology.Order.WithTop
import TauCeti.AlgebraicGeometry.ResidueField

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open AlgebraicTopology AlgebraicTopology.Singular
open HodgeAtoms.Stack HodgeAtoms.Stack.IntegralSubstack HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

/-- If every complex point of `M_{0,n}(Y, β)` (`n ≥ 1`) evaluates into the small diagonal of `Y^n`,
then the reduced image of any integral closed substack of `M_{0,n}(Y, β)` under the product
evaluation morphism has dimension at most `d = dim Y`. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.degree_zero_primary_vanishing.evaluation_image_dimension_le"]
theorem evaluation_image_dimension_le
    (Y : AlgebraicGeometry.SmoothProjectiveComplexVariety) (n : ℕ) (hn : 1 ≤ n)
    (β : IntegralSingularHomology 2 (ComplexPoint Y.over))
    (d : ℕ) [SmoothOfRelativeDimension d Y.structureMap]
    (hEvalConst :
      ∀ (ξ : letI := degreeStableMapProperty_isClosed Y n β
          (degreeStableMapProperty Y n β).fullsubcategory.obj
            ⟨op (Over.mk (𝟙 (Spec (CommRingCat.of ℂ))))⟩),
        ∃ y₀ : Over.mk (𝟙 (Spec (CommRingCat.of ℂ))) ⟶ Y.over,
          ∀ i : Fin n,
            Over.homMk
              (ULift.down (ULiftHom.objDown.{1, 1}
                (((evaluationMorphisms Y n β i).app
                  ⟨op (Over.mk (𝟙 (Spec (CommRingCat.of ℂ))))⟩).toFunctor.obj ξ))).as
              (eval_comp_structureMap Y n β _ ξ i) = y₀)
    (hM : IsSeparatedDMFiniteType (stableMapDMRealization Y n β))
    (hP : IsSeparatedDMFiniteType
      (⟨schemeStack (schemePower Y.over n).left, schemeStackMap (schemePower Y.over n).hom⟩ :
        StackOver (Spec (CommRingCat.of ℂ))))
    (evProper : IsProperMorphismDMStacks hM hP (evaluationProductMorphism Y n β))
    (W : IntegralSubstack.IntegralClosedSubstack (stableMapDMRealization Y n β)) :
    (Classical.choose
      (reducedImageFactorization hM hP (evaluationProductMorphism Y n β) evProper W)).dimension ≤
      (d : WithBot ℕ∞) := by
  classical
  let S : Scheme.{0} := Spec (CommRingCat.of ℂ)
  let B₀ : Over S := Over.mk (𝟙 S)
  let M : StackOver S := stableMapDMRealization Y n β
  let Yn : Over S := schemePower Y.over n
  let P : StackOver S := ⟨schemeStack Yn.left, schemeStackMap Yn.hom⟩
  let ev : StackOver.Hom M P := evaluationProductMorphism Y n β
  let evL : StackInGroupoids.Hom M.X P.X := ev.left
  let diag : Y.over ⟶ Yn := schemePowerLift Y.over n (fun _ => 𝟙 Y.over)
  let Zdiag : Set Yn.left := Set.range diag.left
  let toHom : ∀ {T : Scheme.{0}},
      P.X.toSchPseudofunctor.obj (.mk (op T)) → (T ⟶ Yn.left) :=
    fun x => pt (yoneda.obj Yn.left) x
  have hthin : ∀ {S₀ : Scheme.{0}} {b : Scheme.{0}ᵒᵖ}
      {x y : (schemeStack S₀).toSchPseudofunctor.obj ⟨b⟩} (f g : x ⟶ y), f = g := by
    intro S₀ b x y f g
    cases b with
    | op b => exact Subsingleton.elim (α := x.down ⟶ y.down) f g
  -- Step 1: The small diagonal diag : Y ⟶ Y^n is a closed immersion with Krull dimension d.
  have hYnProps := schemePower_projective_integral Y n
  have hYn_sep : IsSeparated Yn.hom := hYnProps.2.2.2.2.1
  let π₀ : Yn.left ⟶ Y.scheme := WidePullback.π (fun _ : Fin n => Y.over.hom) ⟨0, hn⟩
  have hπ₀_comp : π₀ ≫ Y.structureMap = Yn.hom :=
    WidePullback.π_arrow (fun _ : Fin n => Y.over.hom) ⟨0, hn⟩
  have hπ₀_sep : IsSeparated π₀ := by
    have : IsSeparated (π₀ ≫ Y.structureMap) := by
      rw [hπ₀_comp]
      exact hYn_sep
    exact IsSeparated.of_comp π₀ Y.structureMap
  have hdiag_sec : diag.left ≫ π₀ = 𝟙 Y.scheme :=
    WidePullback.lift_π (fun _ : Fin n => Y.over.hom) Y.over.hom
      (fun _ => 𝟙 Y.scheme) (fun _ => Category.id_comp _) ⟨0, hn⟩
  have hdiag_ci : AlgebraicGeometry.IsClosedImmersion diag.left :=
    Scheme.Hom.isClosedImmersion_of_comp_eq_id diag.left hdiag_sec
  have hZdiag_closed : IsClosed Zdiag := diag.left.isClosedEmbedding.isClosed_range
  have hdim_Y : topologicalKrullDim Y.scheme = (d : WithBot ℕ∞) :=
    @TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension
      ℂ inferInstance Y.scheme Y.structureMap inferInstance d inferInstance
  have hdim_Zdiag : topologicalKrullDim Zdiag = (d : WithBot ℕ∞) := by
    rw [← hdim_Y]
    let eDiag : Zdiag ≃ₜ Y.scheme :=
      { toFun := fun z => π₀ z.1
        invFun := fun y => ⟨diag.left y, ⟨y, rfl⟩⟩
        left_inv := by
          rintro ⟨_, y, rfl⟩
          apply Subtype.ext
          change diag.left (π₀ (diag.left y)) = diag.left y
          have h1 : π₀ (diag.left y) = y := by
            rw [← Scheme.Hom.comp_apply, hdiag_sec]; rfl
          rw [h1]
        right_inv := fun y => by
          change π₀ (diag.left y) = y
          rw [← Scheme.Hom.comp_apply, hdiag_sec]; rfl
        continuous_toFun := π₀.continuous.comp continuous_subtypeVal
        continuous_invFun := diag.left.continuous.subtype_mk _ }
    exact eDiag.isHomeomorph.topologicalKrullDim_eq
  -- Step 2: Helper for points of P.X = schemeStack Yn.left.
  let φP : Yn.left ≃ₜ StackPoints P.X := (isHomeomorph_stackPointsOfScheme_id Yn.left).homeomorph
  have hφP_ofObj : ∀ {T : Scheme.{0}}
      (x : P.X.toSchPseudofunctor.obj (.mk (op T))) (t : T),
      φP.symm (StackPoints.ofObj x t) = toHom x t := by
    intro T x t
    apply φP.injective
    rw [Homeomorph.apply_symm_apply]
    let f : T ⟶ Yn.left := toHom x
    apply Quot.sound
    refine ⟨Spec (T.residueField t),
      ⟨T.residueField t, Field.toIsField (T.residueField t), ⟨Iso.refl _⟩⟩,
      𝟙 (Spec (T.residueField t)), Spec.map (f.residueFieldMap t), ⟨?_⟩⟩
    have heq : pt (yoneda.obj Yn.left)
        ((P.X.toSchPseudofunctor.map (𝟙 (Spec (T.residueField t))).op.toLoc).toFunctor.obj
          ((P.X.toSchPseudofunctor.map (T.fromSpecResidueField t).op.toLoc).toFunctor.obj x)) =
        pt (yoneda.obj Yn.left)
        ((P.X.toSchPseudofunctor.map (Spec.map (f.residueFieldMap t)).op.toLoc).toFunctor.obj
          ((P.X.toSchPseudofunctor.map (Yn.left.fromSpecResidueField (f t)).op.toLoc).toFunctor.obj
            (((Pseudofunctor.StrongTrans.id P.X.toSchPseudofunctor).app (.mk (op Yn.left))).toFunctor.obj
              (show ULift.{1} (Discrete (Yn.left ⟶ Yn.left)) from ⟨⟨𝟙 Yn.left⟩⟩)))) := by
      change 𝟙 _ ≫ T.fromSpecResidueField t ≫ f =
        Spec.map (f.residueFieldMap t) ≫ Yn.left.fromSpecResidueField (f t) ≫ 𝟙 Yn.left
      rw [Category.id_comp, Category.comp_id, Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField]
    exact ⟨homOfEq (yoneda.obj Yn.left) heq, homOfEq (yoneda.obj Yn.left) heq.symm,
      hthin _ _, hthin _ _⟩
  -- Abstract naturality on field points for any morphism of stacks `evX : X ⟶ P.X`.
  have hpt_nat : ∀ (X : StackInGroupoids.{0}) (evX : StackInGroupoids.Hom X P.X)
      (U : Scheme.{0}) (pU : StackInGroupoids.Hom (schemeStack U) X)
      (u : U)
      (ψ : dmFiniteTypeProperStacks.points X → dmFiniteTypeProperStacks.points P.X)
      (hψ : ∀ a : StackFieldPoint X.toSchPseudofunctor,
        ψ (Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩) =
          Quot.mk _ ⟨a.S, a.isSpecOfField, (evX.app ⟨op a.S⟩).toFunctor.obj a.x⟩),
      ψ (StackPoints.ofScheme pU u) =
        StackPoints.ofObj
          ((evX.app (.mk (op U))).toFunctor.obj
            ((pU.app (.mk (op U))).toFunctor.obj
              (show ULift.{1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩))) u := by
    intro X evX U pU u ψ hψ
    let fu := U.fromSpecResidueField u
    have huField : IsSpecOfField (Spec (U.residueField u)) :=
      ⟨U.residueField u, Field.toIsField (U.residueField u), ⟨Iso.refl _⟩⟩
    have hψu := hψ ⟨Spec (U.residueField u), huField,
      (X.toSchPseudofunctor.map fu.op.toLoc).toFunctor.obj
        ((pU.app (.mk (op U))).toFunctor.obj
          (show ULift.{1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩))⟩
    change ψ (Quot.mk _ ⟨Spec (U.residueField u), huField,
      (X.toSchPseudofunctor.map fu.op.toLoc).toFunctor.obj
        ((pU.app (.mk (op U))).toFunctor.obj
          (show ULift.{1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩))⟩) = _
    rw [hψu]
    apply Quot.sound
    refine ⟨Spec (U.residueField u), huField, 𝟙 _, 𝟙 _, ⟨?_⟩⟩
    let y := (pU.app (.mk (op U))).toFunctor.obj
      (show ULift.{1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩)
    have hnat : pt (yoneda.obj Yn.left)
        ((evX.app (.mk (op (Spec (U.residueField u))))).toFunctor.obj
          ((X.toSchPseudofunctor.map fu.op.toLoc).toFunctor.obj y)) =
        pt (yoneda.obj Yn.left)
        ((P.X.toSchPseudofunctor.map fu.op.toLoc).toFunctor.obj
          ((evX.app (.mk (op U))).toFunctor.obj y)) :=
      hom_eq (yoneda.obj Yn.left) ((evX.naturality fu.op.toLoc).hom.toNatTrans.app y)
    have heq : pt (yoneda.obj Yn.left)
        ((P.X.toSchPseudofunctor.map (𝟙 (Spec (U.residueField u))).op.toLoc).toFunctor.obj
          ((evX.app (.mk (op (Spec (U.residueField u))))).toFunctor.obj
            ((X.toSchPseudofunctor.map fu.op.toLoc).toFunctor.obj y))) =
        pt (yoneda.obj Yn.left)
        ((P.X.toSchPseudofunctor.map (𝟙 (Spec (U.residueField u))).op.toLoc).toFunctor.obj
          ((P.X.toSchPseudofunctor.map fu.op.toLoc).toFunctor.obj
            ((evX.app (.mk (op U))).toFunctor.obj y))) := by
      exact congrArg (fun m : Spec (U.residueField u) ⟶ Yn.left => 𝟙 _ ≫ m) hnat
    exact ⟨homOfEq (yoneda.obj Yn.left) heq, homOfEq (yoneda.obj Yn.left) heq.symm,
      hthin _ _, hthin _ _⟩
  -- Step 2b: Every field point of M maps under ev into Zdiag ⊆ Y^n.
  have hM_into_Zdiag : ∀ a : StackFieldPoint M.X.toSchPseudofunctor,
      φP.symm (Quot.mk _ ⟨a.S, a.isSpecOfField, (evL.app ⟨op a.S⟩).toFunctor.obj a.x⟩) ∈ Zdiag := by
    obtain ⟨hFibre, -, hFT, -, -, -⟩ := stableMapDMRealization_properties.{0} Y n β
    obtain ⟨A, -, hLft⟩ := hFT.2
    let sA : A.U ⟶ S := M.str ((A.map.app (.mk (op A.U))).toFunctor.obj
      (show ULift.{1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩))
    have hLft' : LocallyOfFiniteType sA := hLft
    have hJac : JacobsonSpace A.U := LocallyOfFiniteType.jacobsonSpace sA
    let g : A.U ⟶ Yn.left := toHom
      ((evL.app (.mk (op A.U))).toFunctor.obj
        ((A.map.app (.mk (op A.U))).toFunctor.obj
          (show ULift.{1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩)))
    have hg_closed : ∀ c : A.U, IsClosed ({c} : Set A.U) → g c ∈ Zdiag := by
      intro c hc
      let k : S ⟶ A.U := pointOfClosedPoint sA c hc
      let x := (A.map.app (.mk (op S))).toFunctor.obj
        (show ULift.{1} (Discrete (S ⟶ A.U)) from ⟨⟨k⟩⟩)
      have hstr_iso : ∀ {T : Scheme.{0}}
          {u v : M.X.toSchPseudofunctor.obj (.mk (op T))}, (u ≅ v) → M.str u = M.str v :=
        fun {T} _ _ e =>
          hom_eq (yoneda.obj S) ((M.toBase.app (.mk (op T))).toFunctor.map e.hom)
      have hstr_nat : ∀ {U T : Scheme.{0}} (p : StackInGroupoids.Hom (schemeStack U) M.X)
          (v : T ⟶ U),
          M.str ((p.app (.mk (op T))).toFunctor.obj
            (show ULift.{1} (Discrete (T ⟶ U)) from ⟨⟨v⟩⟩)) =
          v ≫ M.str ((p.app (.mk (op U))).toFunctor.obj
            (show ULift.{1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩)) := by
        intro U T p v
        have e1 : (p.app (.mk (op T))).toFunctor.obj
              (show ULift.{1} (Discrete (T ⟶ U)) from ⟨⟨v⟩⟩) ≅
            (M.X.toSchPseudofunctor.map v.op.toLoc).toFunctor.obj
              ((p.app (.mk (op U))).toFunctor.obj
                (show ULift.{1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩)) :=
          ((p.app (.mk (op T))).toFunctor.mapIso
            (eqToIso (congrArg (fun m : T ⟶ U =>
              (show ULift.{1} (Discrete (T ⟶ U)) from ⟨⟨m⟩⟩)) (Category.comp_id v).symm))) ≪≫
            (Cat.Hom.toNatIso (p.naturality v.op.toLoc)).app
              (show ULift.{1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩)
        refine (hstr_iso e1).trans ?_
        exact hom_eq (yoneda.obj S)
          ((M.toBase.naturality v.op.toLoc).hom.toNatTrans.app
            ((p.app (.mk (op U))).toFunctor.obj
              (show ULift.{1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩)))
      have hstr : M.str x = 𝟙 S := by
        rw [hstr_nat A.map k]
        exact pointOfClosedPoint_comp sA c hc
      obtain ⟨ξ, hξ⟩ := ((hFibre S (𝟙 S)).2 x).mp hstr
      obtain ⟨y₀, hy₀⟩ := hEvalConst ξ
      have hkg : k ≫ g = y₀.left ≫ diag.left := by
        have eA : x ≅ (M.X.toSchPseudofunctor.map k.op.toLoc).toFunctor.obj
            ((A.map.app (.mk (op A.U))).toFunctor.obj
              (show ULift.{1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩)) :=
          ((A.map.app (.mk (op S))).toFunctor.mapIso
            (eqToIso (congrArg (fun m : S ⟶ A.U =>
              (show ULift.{1} (Discrete (S ⟶ A.U)) from ⟨⟨m⟩⟩)) (Category.comp_id k).symm))) ≪≫
            (Cat.Hom.toNatIso (A.map.naturality k.op.toLoc)).app
              (show ULift.{1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩)
        have eEv : (evL.app (.mk (op S))).toFunctor.obj x ≅
            (P.X.toSchPseudofunctor.map k.op.toLoc).toFunctor.obj
              ((evL.app (.mk (op A.U))).toFunctor.obj
                ((A.map.app (.mk (op A.U))).toFunctor.obj
                  (show ULift.{1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩))) :=
          ((evL.app (.mk (op S))).toFunctor.mapIso eA) ≪≫
            (Cat.Hom.toNatIso (evL.naturality k.op.toLoc)).app
              ((A.map.app (.mk (op A.U))).toFunctor.obj
                (show ULift.{1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩))
        have hleft : toHom ((evL.app (.mk (op S))).toFunctor.obj x) = k ≫ g :=
          hom_eq (yoneda.obj Yn.left) eEv.hom
        rw [← hleft, ← hξ]
        change eqToHom rfl ≫ (schemePowerLift Y.over n (fun i =>
          Over.homMk
            (ULift.down (ULiftHom.objDown.{1, 1}
              (((evaluationMorphisms Y n β i).app ⟨op B₀⟩).toFunctor.obj ξ))).as
            (eval_comp_structureMap Y n β B₀ ξ i))).left = y₀.left ≫ diag.left
        rw [eqToHom_refl, Category.id_comp, funext hy₀]
        have hcomp := schemePowerLift_comp Y.over n y₀ (fun _ => 𝟙 Y.over)
        have hfun : (fun _ : Fin n => y₀ ≫ 𝟙 Y.over) = fun _ : Fin n => y₀ := by
          funext _; exact Category.comp_id y₀
        rw [hfun] at hcomp
        exact congrArg Over.Hom.left hcomp.symm
      have hkc : k (IsLocalRing.closedPoint ℂ) = c := by
        let kpair : {p : S ⟶ A.U // p ≫ sA = 𝟙 S} :=
          (pointEquivClosedPoint sA).symm ⟨c, mem_closedPoints_iff.mpr hc⟩
        have hkpair_val : kpair.1 = k := rfl
        rw [← hkpair_val]
        have h1 := pointEquivClosedPoint_apply_coe sA kpair
        have h2 : (pointEquivClosedPoint sA) kpair = ⟨c, mem_closedPoints_iff.mpr hc⟩ :=
          Equiv.apply_symm_apply _ _
        rw [h2] at h1
        exact h1.symm
      rw [← hkc]
      change (k ≫ g) (IsLocalRing.closedPoint ℂ) ∈ Zdiag
      rw [hkg]
      exact ⟨y₀.left (IsLocalRing.closedPoint ℂ), rfl⟩
    have hg_all : ∀ u : A.U, g u ∈ Zdiag := by
      intro u
      by_contra hu
      have hopen : IsOpen ((g ⁻¹' Zdiag)ᶜ : Set A.U) := (hZdiag_closed.preimage g.continuous).isOpen_compl
      obtain ⟨c, hc_mem, hc_closed⟩ := nonempty_inter_closedPoints
        (X := A.U) (Z := (g ⁻¹' Zdiag)ᶜ) ⟨u, hu⟩ hopen.isLocallyClosed
      exact hc_mem (hg_closed c (mem_closedPoints_iff.mp hc_closed))
    intro a
    obtain ⟨ψev, -, hψev⟩ := exists_continuous_points_map_mk evL
    have hSurj := Stack.smoothAtlas_pointOfScheme_surjective M.X A
    obtain ⟨u, hu⟩ := hSurj (Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩)
    change StackPoints.ofScheme A.map u = Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩ at hu
    have h1 : (Quot.mk _ ⟨a.S, a.isSpecOfField, (evL.app ⟨op a.S⟩).toFunctor.obj a.x⟩ :
        StackPoints P.X) = ψev (StackPoints.ofScheme A.map u) := by
      rw [hu]
      exact (hψev a).symm
    have h2 := hpt_nat M.X evL A.U A.map u ψev hψev
    rw [h1, h2, hφP_ofObj]
    exact hg_all u
  -- Step 3 & 4 (abstracted over `X` and `evX` to avoid unfolding `stableMapDMRealization`).
  have hdim_of_into :
      ∀ (X : StackOver S) (hX : IsSeparatedDMFiniteType X)
        (evX : StackOver.Hom X P) (hEvX : IsProperMorphismDMStacks hX hP evX)
        (WX : IntegralSubstack.IntegralClosedSubstack X),
        (∀ a : StackFieldPoint X.X.toSchPseudofunctor,
          φP.symm (Quot.mk _ ⟨a.S, a.isSpecOfField,
            (evX.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩) ∈ Zdiag) →
        (Classical.choose (reducedImageFactorization hX hP evX hEvX WX)).dimension ≤
          (d : WithBot ℕ∞) := by
    intro X hX evX hEvX WX hX_into
    let V := Classical.choose (reducedImageFactorization hX hP evX hEvX WX)
    have hV_spec := Classical.choose_spec (reducedImageFactorization hX hP evX hEvX WX)
    obtain ⟨hW, hV, factor, hfac_proper, ⟨ecomp⟩, hdense⟩ := hV_spec
    obtain ⟨ιV, hιV_emb, hιV_eq⟩ := V.W.exists_isClosedEmbedding_points
    let _ : TopologicalSpace (dmFiniteTypeProperStacks.points V.W.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology V.W.toStack
    let _ : TopologicalSpace (dmFiniteTypeProperStacks.points P.X) :=
      dmFiniteTypeProperStacks.pointsTopology P.X
    let fV : dmFiniteTypeProperStacks.points V.W.toStack → Yn.left := φP.symm ∘ ιV
    have hfV_cont : Continuous fV := φP.symm.continuous.comp hιV_emb.continuous
    have hfV_mem : ∀ y : dmFiniteTypeProperStacks.points V.W.toStack, fV y ∈ Zdiag := by
      have hdense_sub :
          {y | ∃ a : StackFieldPoint WX.W.toStack.toSchPseudofunctor,
            y = (show dmFiniteTypeProperStacks.points V.W.toStack from
              Quot.mk _ ⟨a.S, a.isSpecOfField, (factor.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)} ⊆
          fV ⁻¹' Zdiag := by
        rintro y ⟨a, rfl⟩
        show φP.symm (ιV (Quot.mk _ ⟨a.S, a.isSpecOfField,
          (factor.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)) ∈ Zdiag
        rw [hιV_eq ⟨a.S, a.isSpecOfField, (factor.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩]
        have hsame :
            (Quot.mk _ ⟨a.S, a.isSpecOfField,
                ((factor.left.app ⟨op a.S⟩).toFunctor.obj a.x).obj⟩ : StackPoints P.X) =
              Quot.mk _ ⟨a.S, a.isSpecOfField,
                (evX.left.app ⟨op a.S⟩).toFunctor.obj a.x.obj⟩ := by
          apply Quot.sound
          refine ⟨a.S, a.isSpecOfField, 𝟙 a.S, 𝟙 a.S, ⟨?_⟩⟩
          have heapp : pt (yoneda.obj Yn.left)
              ((factor.left.app ⟨op a.S⟩).toFunctor.obj a.x).obj =
              pt (yoneda.obj Yn.left)
              ((evX.left.app ⟨op a.S⟩).toFunctor.obj a.x.obj) :=
            hom_eq (yoneda.obj Yn.left) ((ecomp.hom.as.app ⟨op a.S⟩).toNatTrans.app a.x)
          have heq : pt (yoneda.obj Yn.left)
              ((P.X.toSchPseudofunctor.map (𝟙 a.S).op.toLoc).toFunctor.obj
                ((factor.left.app ⟨op a.S⟩).toFunctor.obj a.x).obj) =
              pt (yoneda.obj Yn.left)
              ((P.X.toSchPseudofunctor.map (𝟙 a.S).op.toLoc).toFunctor.obj
                ((evX.left.app ⟨op a.S⟩).toFunctor.obj a.x.obj)) := by
            exact congrArg (fun m : a.S ⟶ Yn.left => 𝟙 a.S ≫ m) heapp
          exact ⟨homOfEq (yoneda.obj Yn.left) heq, homOfEq (yoneda.obj Yn.left) heq.symm,
            hthin _ _, hthin _ _⟩
        rw [hsame]
        exact hX_into ⟨a.S, a.isSpecOfField, a.x.obj⟩
      have hcl : Set.univ ⊆ fV ⁻¹' Zdiag := by
        rw [← hdense.closure_eq]
        exact closure_minimal hdense_sub (hZdiag_closed.preimage hfV_cont)
      exact fun y => hcl (Set.mem_univ y)
    -- Step 4: Represent V.W as a closed subscheme jV : ZV ⟶ Yn.left and bound its Krull dimension.
    let PV : P.X.toSchPseudofunctor.ObjectProperty := V.W.objects
    have _ : PV.IsClosedUnderIsomorphisms := V.W.isClosedUnderIsomorphisms
    have _ : PV.IsClosedUnderMapObj := V.W.isClosedUnderMapObj
    let hStackV : PV.fullsubcategory.IsStack Scheme.fppfTopology :=
      V.W.isStack
    have hCI : Stack.IsClosedImmersion (X := V.W.toStack) (Y := P.X) PV.ι :=
      V.W.isClosedImmersion
    obtain ⟨R, hR⟩ : ∃ R : SpaceRep PV.ι (Pseudofunctor.StrongTrans.id (schemeStack Yn.left).toSchPseudofunctor),
        MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion R.toBase :=
      hCI.2.2 Yn.left (Pseudofunctor.StrongTrans.id (schemeStack Yn.left).toSchPseudofunctor)
    let gid : yoneda.obj Yn.left ⟶ yoneda.obj Yn.left := 𝟙 _
    let ZV : Scheme.{0} := hR.1.pullback gid
    let jV : ZV ⟶ Yn.left := hR.1.snd gid
    have hjV_ci : AlgebraicGeometry.IsClosedImmersion jV := hR.property_snd gid
    let fst : yoneda.obj ZV ⟶ R.space := hR.1.fst gid
    have hpb : IsPullback fst (yoneda.map jV) R.toBase gid := hR.1.isPullback gid
    have hfst_iso : IsIso fst := hpb.isIso_fst_of_isIso
    have hw : fst ≫ R.toBase = yoneda.map jV := by simpa [gid] using hpb.w
    obtain ⟨qV, -, hqV⟩ := fullSubstack_pullback_atlas (Z := P) PV hStackV
      (Pseudofunctor.StrongTrans.id (schemeStack Yn.left).toSchPseudofunctor)
      jV R (asIso fst).symm hw
    have hid_rep : ∀ (Q : MorphismProperty Scheme.{0}), (∀ T : Scheme.{0}, Q (𝟙 T)) →
        IsRepresentableWith (HoldsViaSome Q)
          (Pseudofunctor.StrongTrans.id (schemeStack Yn.left).toSchPseudofunctor) := by
      intro Q hQ
      refine ⟨P.X.isGroupoid, P.X.isGroupoid, fun T t => ?_⟩
      let idF := Pseudofunctor.StrongTrans.id (schemeStack Yn.left).toSchPseudofunctor
      let equivFun (b : Scheme.{0}ᵒᵖ) :
          (CategoryTheory.Pseudofunctor.ofPresheaf.{1} (yoneda.obj T)).obj ⟨b⟩ ⥤
            CategoricalPullback (idF.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor :=
        { obj := fun x => ⟨(t.app ⟨b⟩).toFunctor.obj x, x, Iso.refl _⟩
          map := fun φ => ⟨(t.app ⟨b⟩).toFunctor.map φ, φ, hthin _ _⟩
          map_id := fun _ => by apply CategoricalPullback.hom_ext <;> exact hthin _ _
          map_comp := fun _ _ => by apply CategoricalPullback.hom_ext <;> exact hthin _ _ }
      let invFun (b : Scheme.{0}ᵒᵖ) :
          CategoricalPullback (idF.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor ⥤
            (CategoryTheory.Pseudofunctor.ofPresheaf.{1} (yoneda.obj T)).obj ⟨b⟩ :=
        { obj := fun c => c.snd
          map := fun φ => φ.snd }
      let eqv (b : Scheme.{0}ᵒᵖ) :
          (CategoryTheory.Pseudofunctor.ofPresheaf.{1} (yoneda.obj T)).obj ⟨b⟩ ≌
            CategoricalPullback (idF.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor :=
        CategoryTheory.Equivalence.mk (equivFun b) (invFun b)
          (NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => hthin _ _))
          (NatIso.ofComponents
            (fun c => CategoricalPullback.mkIso c.iso.symm (Iso.refl _) (hthin _ _))
            (fun _ => by apply CategoricalPullback.hom_ext <;> exact hthin _ _))
      let R_id : SpaceRep idF t :=
        { space := yoneda.obj T
          isAlgebraicSpace := (AlgSpace.ofScheme.obj T).property
          equiv := equivFun
          isEquivalence := fun b => (eqv b).isEquivalence_functor
          naturality := fun {b b'} u => NatIso.ofComponents
            (fun x => CategoricalPullback.mkIso
              ((Cat.Hom.toNatIso (t.naturality u.toLoc)).app x) (Iso.refl _) (hthin _ _))
            (fun _ => by
              apply CategoricalPullback.hom_ext <;> exact hthin _ _) }
      refine ⟨R_id, ?_⟩
      have htoBase : R_id.toBase = 𝟙 (yoneda.obj T) := by
        ext b x
        rfl
      let πT : EtalePresentation (yoneda.obj T) :=
        { U := T
          a := 𝟙 (yoneda.obj T)
          isEtaleAtlas := EtaleAtlas.of_isIso (𝟙 (yoneda.obj T)) }
      refine ⟨πT, ?_⟩
      rw [htoBase, Category.comp_id]
      have hpre : yoneda.preimage (𝟙 (yoneda.obj T)) = 𝟙 T := by
        apply yoneda.map_injective
        rw [yoneda.map_preimage, yoneda.map_id]
      rw [hpre]
      exact hQ T
    have hid_etale : IsRepresentableWith (HoldsViaSome @Etale)
        (Pseudofunctor.StrongTrans.id (schemeStack Yn.left).toSchPseudofunctor) :=
      hid_rep @Etale (fun _ => inferInstance)
    have hid_surj : IsRepresentableWith (HoldsViaSome @Surjective)
        (Pseudofunctor.StrongTrans.id (schemeStack Yn.left).toSchPseudofunctor) :=
      hid_rep @Surjective (fun _ => inferInstance)
    have hdim_V : topologicalKrullDim ZV = V.dimension :=
      V.dimension_eq_atlas ZV qV (hqV _ hid_etale) (hqV _ hid_surj)
    have hrange_jV : ∀ z : ZV, jV z ∈ Zdiag := by
      intro z
      let Tz : Scheme.{0} := Spec (ZV.residueField z)
      have hzField : IsSpecOfField Tz :=
        ⟨ZV.residueField z, Field.toIsField (ZV.residueField z), ⟨Iso.refl _⟩⟩
      let cz : Tz ⟶ ZV := ZV.fromSpecResidueField z
      let obj := (R.equiv (op Tz)).obj
        (show ULift.{1} (Discrete (R.space.obj (op Tz))) from ⟨⟨fst.app (op Tz) cz⟩⟩)
      have hsnd : pt (yoneda.obj Yn.left) obj.snd = cz ≫ jV := by
        change (R.toBase.app (op Tz)) (fst.app (op Tz) cz) = cz ≫ jV
        have h1 := congrArg (fun φ : yoneda.obj ZV ⟶ yoneda.obj Yn.left => φ.app (op Tz) cz) hw
        simpa using h1
      have hpt_eq : ιV (Quot.mk _ ⟨Tz, hzField, obj.fst⟩) =
          StackPoints.ofObj
            (show P.X.toSchPseudofunctor.obj (.mk (op ZV)) from ⟨⟨jV⟩⟩) z := by
        rw [hιV_eq ⟨Tz, hzField, obj.fst⟩]
        apply Quot.sound
        refine ⟨Tz, hzField, 𝟙 Tz, 𝟙 Tz, ⟨?_⟩⟩
        have hobj_eq : pt (yoneda.obj Yn.left) ((PV.ι.app (.mk (op Tz))).toFunctor.obj obj.fst) =
            cz ≫ jV :=
          (hom_eq (yoneda.obj Yn.left) obj.iso.hom).trans hsnd
        have heq : pt (yoneda.obj Yn.left)
            ((P.X.toSchPseudofunctor.map (𝟙 Tz).op.toLoc).toFunctor.obj obj.fst.obj) =
            pt (yoneda.obj Yn.left)
            ((P.X.toSchPseudofunctor.map (𝟙 Tz).op.toLoc).toFunctor.obj
              ((P.X.toSchPseudofunctor.map cz.op.toLoc).toFunctor.obj
                (show P.X.toSchPseudofunctor.obj (.mk (op ZV)) from ⟨⟨jV⟩⟩))) := by
          change 𝟙 Tz ≫ toHom obj.fst.obj = 𝟙 Tz ≫ cz ≫ jV
          rw [Category.id_comp, Category.id_comp]
          exact hobj_eq
        exact ⟨homOfEq (yoneda.obj Yn.left) heq, homOfEq (yoneda.obj Yn.left) heq.symm,
          hthin _ _, hthin _ _⟩
      have hjVz : jV z = fV (Quot.mk _ ⟨Tz, hzField, obj.fst⟩) := by
        change toHom (show P.X.toSchPseudofunctor.obj (.mk (op ZV)) from ⟨⟨jV⟩⟩) z =
          φP.symm (ιV (Quot.mk _ ⟨Tz, hzField, obj.fst⟩))
        rw [hpt_eq, hφP_ofObj]
      rw [hjVz]
      exact hfV_mem _
    rw [← hdim_V, ← hdim_Zdiag]
    let incl : ZV → Zdiag := fun z => ⟨jV z, hrange_jV z⟩
    have hind : Topology.IsInducing incl := by
      refine (Topology.isInducing_iff_nhds).mpr fun z => ?_
      have h1 := jV.isClosedEmbedding.isInducing.nhds_eq_comap z
      rw [nhds_subtype_eq_comap, Filter.comap_comap]
      exact h1
    exact hind.topologicalKrullDim_le
  exact hdim_of_into M hM ev evProper W hM_into_Zdiag

end HodgeAtoms
