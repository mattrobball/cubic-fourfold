module

public import StacksFrontier.AlgebraicGeometry.Artin.ContractionSolutionCurveFamilyRelocalize
public import StacksFrontier.AlgebraicGeometry.Quot.ComplexesStackFiniteTypeReduction
public import StacksFrontier.AlgebraicGeometry.Quot.StackOfSpacesDiagonal
public import StacksFrontier.AlgebraicGeometry.Quot.IsomorphismLocusInRelativeMorphisms
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.diagonal_and_marked_atlas.prestable_marked_isom_lfp.family_space_restriction
public import HodgeAtoms.Nodes.def.stack_layer.stacks_bridge.space_restriction
public import HodgeAtoms.Nodes.def.stack_layer.marked_curve_stack
public import HodgeAtoms.Nodes.def.stack_layer.holds_via_some_etale_presentation
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_families.is_stack.fppf_recognition.etale_locally.etale_atlas_local_model
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction_is_algebraic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.relative_dimension.prestable_pure_dimensional_one
import StacksFrontier.AlgebraicGeometry.Spaces.Limits.RelativeDimensionDescent
import StacksFrontier.RingTheory.RelativeDimension.QuasiFinite
import TauCeti.AlgebraicGeometry.Scheme.LocalDimension
import TauCeti.Topology.KrullDimension.Local
import TauCeti.AlgebraicGeometry.Curves.Prestable
import TauCeti.AlgebraicGeometry.Curves.PointedPrestable.Basic

public noncomputable section
open CategoryTheory CategoryTheory.Limits Stacks.AlgebraicGeometry
namespace HodgeAtoms.Stack
universe u

/-- The fibre dimension condition for a bounded model of a prestable family. -/
theorem markedCurveFamily_relativeDimensionLE
    {T : _root_.AlgebraicGeometry.Scheme.{u}} {n : ℕ} (C : MarkedCurveFamily T n)
    (π : EtalePresentation C.space.left.obj)
    (B : BigFppfSite.{u}) (hT : B.Contains T) (hπ : B.Contains π.U) :
    let Z := (StacksBridge.spaceRestriction B T hT C.space.left.obj C.space.hom.hom).toFunctor
    ∀ x : Space.points B T hT Z, ∃ e : ℕ, e ≤ 1 ∧ Space.HoldsOnEveryEtaleChartAtPoint B T hT
      (@HasFiberDimensionAt.{u} (e : ENat)) (terminal.from Z) x := by
  intro Z
  let q : C.space.left.obj ⟶ yoneda.obj T := C.space.hom.hom
  let rA : π.U ⟶ T := yoneda.preimage (π.a ≫ q)
  have hrA : π.a ≫ q = yoneda.map rA := (yoneda.map_preimage _).symm
  have hbound : fiberDimensionLE 1 rA := by
    show ∀ x : π.U, Stacks.topologicalKrullDimAt (rA.fiber (rA x)) (rA.asFiber x) ≤
      ((1 : ℕ) : WithBot ℕ∞)
    intro x
    obtain ⟨𝒰, h𝒰⟩ := C.etaleLocally
    obtain ⟨h𝒰surj, h𝒰et⟩ :=
      (AlgebraicGeometry.Scheme.ofArrows_mem_precoverage_iff
        (@AlgebraicGeometry.Etale.{u} : MorphismProperty AlgebraicGeometry.Scheme.{u})).mp 𝒰.mem₀
    obtain ⟨i, hi⟩ := h𝒰surj (rA x)
    obtain ⟨v, hv⟩ := hi
    obtain ⟨P, e₀, he₀, -⟩ := h𝒰 i
    let e : pullback q (yoneda.map (𝒰.f i)) ≅ yoneda.obj P.total := e₀
    have he : e.hom ≫ yoneda.map P.toBase = pullback.snd q (yoneda.map (𝒰.f i)) := he₀
    have he' : e.inv ≫ pullback.snd q (yoneda.map (𝒰.f i)) = yoneda.map P.toBase := by
      rw [← he, e.inv_hom_id_assoc]
    have hP : IsPullback (e.inv ≫ pullback.fst q (yoneda.map (𝒰.f i)))
        (yoneda.map P.toBase) q (yoneda.map (𝒰.f i)) := by
      refine IsPullback.of_iso_pullback ⟨?_⟩ e.symm rfl he'
      rw [Category.assoc, pullback.condition, ← Category.assoc, he']
    obtain ⟨c, hc, hcet, -⟩ := etaleAtlas_localModel q π.a π.isEtaleAtlas rA hrA (𝒰.f i)
      P.toBase (e.inv ≫ pullback.fst q (yoneda.map (𝒰.f i))) hP
    haveI : AlgebraicGeometry.Etale c := hcet
    haveI : AlgebraicGeometry.Etale (𝒰.f i) := h𝒰et i
    obtain ⟨ptA, hptA⟩ : ∃ pt : ↥(pullback rA (𝒰.f i)), pullback.fst rA (𝒰.f i) pt = x := by
      have hx : x ∈ Set.range (pullback.fst rA (𝒰.f i)) := by
        rw [AlgebraicGeometry.Scheme.Pullback.range_fst]
        exact ⟨v, hv⟩
      exact hx
    have h1 := topologicalKrullDimAt_fiber_eq_of_etale_square (pullback.snd rA (𝒰.f i))
      (pullback.fst rA (𝒰.f i)) (𝒰.f i) rA pullback.condition ptA
    rw [hptA] at h1
    have h2 := topologicalKrullDimAt_fiber_eq_of_etale_square (pullback.snd rA (𝒰.f i)) c
      (𝟙 (𝒰.X i)) P.toBase (hc.trans (Category.comp_id _).symm) ptA
    have hfible : Stacks.topologicalKrullDimAt (P.toBase.fiber (P.toBase (c ptA)))
        (P.toBase.asFiber (c ptA)) ≤ ((1 : ℕ) : WithBot ℕ∞) := by
      letI : (P.toBase.fiber (P.toBase (c ptA))).Over
          (AlgebraicGeometry.Spec (.of ↥((𝒰.X i).residueField (P.toBase (c ptA))))) :=
        ⟨P.toBase.fiberToSpecResidueField (P.toBase (c ptA))⟩
      haveI : AlgebraicGeometry.LocallyOfFiniteType
          ((P.toBase.fiber (P.toBase (c ptA))) ↘
            AlgebraicGeometry.Spec (.of ↥((𝒰.X i).residueField (P.toBase (c ptA))))) :=
        inferInstanceAs (AlgebraicGeometry.LocallyOfFiniteType
          (pullback.snd P.toBase ((𝒰.X i).fromSpecResidueField (P.toBase (c ptA)))))
      haveI : TauCeti.AlgebraicGeometry.PrestableFamily P.toBase := P.prestableFamily
      have hpstF : TauCeti.AlgebraicGeometry.PrestableFamily
          (P.toBase.fiberToSpecResidueField (P.toBase (c ptA))) :=
        TauCeti.AlgebraicGeometry.PrestableFamily.fiberToSpecResidueField P.toBase _
      have hpure := prestableFamily_isPureDimensional_one
        (P.toBase.fiberToSpecResidueField (P.toBase (c ptA))) (hpst := hpstF)
      have hTau := TauCeti.AlgebraicGeometry.topologicalKrullDimAt_eq_of_isPureDimensional
        ↥((𝒰.X i).residueField (P.toBase (c ptA))) hpure (P.toBase.asFiber (c ptA))
      have hconv : TauCeti.topologicalKrullDimAt (P.toBase.fiber (P.toBase (c ptA)))
          (P.toBase.asFiber (c ptA)) =
          Stacks.topologicalKrullDimAt (P.toBase.fiber (P.toBase (c ptA)))
            (P.toBase.asFiber (c ptA)) := by
        rw [TauCeti.topologicalKrullDimAt_eq_iInf, ← Stacks.krullDimAt_eq_topologicalKrullDimAt]
        rfl
      rw [← hconv, hTau]
    rw [← h1, h2]
    exact hfible
  obtain ⟨V, xchart, echart, hechart, key⟩ :=
    StacksBridge.exists_chart_spaceRestriction B T hT C.space.left.obj q π hπ
  have hZ : IsAlgebraicSpace B T hT Z :=
    (markedCurveFamily_spaceRestriction_props C π B hT hπ).1
  let termObj : BigFppfOver B T hT := Over.mk (𝟙 (B.obj hT))
  let hV : V ⟶ termObj := Over.homMk V.hom (by simp [termObj])
  have hterm : IsTerminal (yoneda.obj termObj) :=
    (Over.mkIdTerminal (X := B.obj hT)).isTerminalObj yoneda _
  let eiso : yoneda.obj termObj ≅ ⊤_ ((BigFppfOver B T hT)ᵒᵖ ⥤ Type u) :=
    { hom := terminal.from _
      inv := hterm.from _
      hom_inv_id := hterm.hom_ext _ _
      inv_hom_id := terminal.hom_ext _ _ }
  have hPchart : fiberDimensionLE 1 ((BigFppfOver.toScheme B T hT).map hV) := by
    change fiberDimensionLE 1 (B.inclusion.map V.hom)
    rw [← hechart, hrA, yonedaEquiv_yoneda_map]
    exact (MorphismProperty.cancel_left_of_respectsIso (fiberDimensionLE 1) echart.hom rA).2
      hbound
  have hrel : Space.HasRelativeDimensionLE 1 B T hT (terminal.from Z) :=
    Space.hasRelativeDimensionLE_of_holdsOnSurjectiveEtaleChart B T hT hZ (terminal.from Z) 1
      ⟨V, termObj, yonedaEquiv.symm xchart, eiso.hom, hV,
        key _ π.isEtaleAtlas.etale, Space.presheaf_etale_of_iso B T hT eiso,
        key _ π.isEtaleAtlas.surjective, terminal.hom_ext _ _, hPchart⟩
  exact hrel

end HodgeAtoms.Stack
