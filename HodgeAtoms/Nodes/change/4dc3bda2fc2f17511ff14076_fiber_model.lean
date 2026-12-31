module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_family_pullback
import TauCeti.AlgebraicGeometry.Morphisms.Etale.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.CategoryTheory.Groupoid.Discrete

public section

open CategoryTheory AlgebraicGeometry Limits
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A whole geometric fiber of a marked prestable algebraic-space family has a scheme
model over the geometric point identifying the projection and all its markings. -/
@[blueprint "marked_curve_geometric_fiber_scheme_model"]
theorem MarkedCurveFamily.geometricFiber_scheme_model
    {T : Scheme.{u}} {r : ℕ} (X : MarkedCurveFamily T r) (K : Type u)
    [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ T) :
    let F := X.pullback s
    ∃ (P : PointedPrestableFamily (Spec (.of K)) r)
      (e : yoneda.obj P.total ≅ F.space.left.obj),
      e.hom ≫ F.space.hom.hom = yoneda.map P.toBase ∧
        ∀ i, yoneda.map (P.marking i) ≫ e.hom = (F.marking i).hom := by
  classical
  dsimp only
  obtain ⟨𝒰, h𝒰⟩ := X.etaleLocally
  have hstab : Scheme.etalePrecoverage.IsStableUnderBaseChange :=
    @Scheme.instIsStableUnderBaseChangePrecoverageOfIsJointlySurjectivePreservingOfIsStableUnderBaseChange
      @Etale.{u} (Scheme.isJointlySurjectivePreserving _) inferInstance
  haveI : Scheme.JointlySurjective Scheme.etalePrecoverage :=
    Scheme.instJointlySurjectivePrecoverage (P := @Etale)
  obtain ⟨i, y, -⟩ := Scheme.Cover.exists_eq (𝒰.pullback₁ s) (IsLocalRing.closedPoint K)
  let iU : 𝒰.I₀ := i
  haveI : Etale (𝒰.f iU) := 𝒰.map_prop iU
  have hEt : Etale (Limits.pullback.fst s (𝒰.f iU)) :=
    MorphismProperty.pullback_fst _ _ inferInstance
  haveI := hEt
  have hJac : JacobsonSpace (Limits.pullback s (𝒰.f iU) : Scheme.{u}) :=
    LocallyOfFiniteType.jacobsonSpace (Limits.pullback.fst s (𝒰.f iU))
  obtain ⟨w, -, hw⟩ :=
    nonempty_inter_closedPoints (X := (Limits.pullback s (𝒰.f iU) : Scheme.{u})) (Z := Set.univ)
      ⟨y, trivial⟩ isClosed_univ.isLocallyClosed
  let k : Spec (.of K) ⟶ Limits.pullback s (𝒰.f iU) :=
    pointOfClosedPoint (Limits.pullback.fst s (𝒰.f iU)) w hw
  have hk : k ≫ Limits.pullback.fst s (𝒰.f iU) = 𝟙 _ :=
    pointOfClosedPoint_comp (Limits.pullback.fst s (𝒰.f iU)) w hw
  let si : Spec (.of K) ⟶ 𝒰.X iU := k ≫ Limits.pullback.snd s (𝒰.f iU)
  have hsi : si ≫ 𝒰.f iU = s := by
    dsimp [si]
    rw [Category.assoc, ← Limits.pullback.condition, ← Category.assoc, hk, Category.id_comp]
  obtain ⟨P0, e0, he0, hm0⟩ := h𝒰 iU
  let P := P0.pullback si
  have eqChartBase : (yoneda.map P0.toBase) ≫ 𝟙 _ =
      e0.inv ≫ Limits.pullback.snd X.space.hom.hom (yoneda.map (𝒰.f iU)) := by
    rw [Category.comp_id, ← he0, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have eqBase : (yoneda.map si) ≫ 𝟙 _ = (𝟙 _) ≫ (yoneda.map si) := by simp
  let isoChart := asIso (Limits.pullback.map _ _ _ _ e0.inv (𝟙 _) (𝟙 _) eqChartBase eqBase)
  have h2 : (yoneda.map si) ≫ (yoneda.map (𝒰.f iU)) = yoneda.map s := by
    rw [← yoneda.map_comp, hsi]
  let isoIterated : Limits.pullback
      (Limits.pullback.snd X.space.hom.hom (yoneda.map (𝒰.f iU))) (yoneda.map si) ≅
      Limits.pullback X.space.hom.hom (yoneda.map s) :=
    Limits.pullbackLeftPullbackSndIso X.space.hom.hom (yoneda.map (𝒰.f iU)) (yoneda.map si) ≪≫
      Limits.pullback.congrHom rfl h2
  let isoPresh : Limits.pullback (yoneda.map P0.toBase) (yoneda.map si) ≅
      Limits.pullback X.space.hom.hom (yoneda.map s) := isoChart ≪≫ isoIterated
  have hCong : (Limits.pullback.congrHom rfl h2).hom ≫
      Limits.pullback.snd X.space.hom.hom (yoneda.map s) =
      Limits.pullback.snd X.space.hom.hom ((yoneda.map si) ≫ (yoneda.map (𝒰.f iU))) := by
    dsimp only [Limits.pullback.congrHom]
    dsimp only [Limits.pullback.map]
    change (Limits.pullback.lift
        (Limits.pullback.fst X.space.hom.hom ((yoneda.map si) ≫ (yoneda.map (𝒰.f iU))) ≫ 𝟙 _)
        (Limits.pullback.snd X.space.hom.hom ((yoneda.map si) ≫ (yoneda.map (𝒰.f iU))) ≫ 𝟙 _) _ ≫
      Limits.pullback.snd X.space.hom.hom (yoneda.map s)) = _
    calc
      _ = Limits.pullback.snd X.space.hom.hom ((yoneda.map si) ≫ (yoneda.map (𝒰.f iU))) ≫ 𝟙 _ :=
        Limits.pullback.lift_snd _ _ _
      _ = Limits.pullback.snd X.space.hom.hom ((yoneda.map si) ≫ (yoneda.map (𝒰.f iU))) := by simp
  have hIter : isoIterated.hom ≫ Limits.pullback.snd X.space.hom.hom (yoneda.map s) =
      Limits.pullback.snd (Limits.pullback.snd X.space.hom.hom (yoneda.map (𝒰.f iU)))
        (yoneda.map si) := by
    change (Limits.pullbackLeftPullbackSndIso X.space.hom.hom (yoneda.map (𝒰.f iU))
        (yoneda.map si)).hom ≫
      (Limits.pullback.congrHom rfl h2).hom ≫
        Limits.pullback.snd X.space.hom.hom (yoneda.map s) = _
    calc
      ((Limits.pullbackLeftPullbackSndIso X.space.hom.hom (yoneda.map (𝒰.f iU))
          (yoneda.map si)).hom ≫ (Limits.pullback.congrHom rfl h2).hom) ≫
          Limits.pullback.snd X.space.hom.hom (yoneda.map s) =
          (Limits.pullbackLeftPullbackSndIso X.space.hom.hom (yoneda.map (𝒰.f iU))
            (yoneda.map si)).hom ≫
            ((Limits.pullback.congrHom rfl h2).hom ≫
              Limits.pullback.snd X.space.hom.hom (yoneda.map s)) :=
        Category.assoc _ _ _
      _ = (Limits.pullbackLeftPullbackSndIso X.space.hom.hom (yoneda.map (𝒰.f iU))
          (yoneda.map si)).hom ≫
            Limits.pullback.snd X.space.hom.hom
              ((yoneda.map si) ≫ (yoneda.map (𝒰.f iU))) :=
        congrArg (fun g =>
          (Limits.pullbackLeftPullbackSndIso X.space.hom.hom (yoneda.map (𝒰.f iU))
            (yoneda.map si)).hom ≫ g) hCong
      _ = Limits.pullback.snd
          (Limits.pullback.snd X.space.hom.hom (yoneda.map (𝒰.f iU))) (yoneda.map si) :=
        Limits.pullbackLeftPullbackSndIso_hom_snd _ _ _
  have hChart : isoChart.hom ≫
      Limits.pullback.snd (Limits.pullback.snd X.space.hom.hom (yoneda.map (𝒰.f iU)))
        (yoneda.map si) = Limits.pullback.snd (yoneda.map P0.toBase) (yoneda.map si) := by
    dsimp only [isoChart]
    rw [asIso_hom]
    simp [Limits.pullback.map]
  let e : yoneda.obj P.total ≅ (X.pullback s).space.left.obj :=
    PreservesPullback.iso yoneda P0.toBase si ≪≫ isoPresh
  have hCongFst : (Limits.pullback.congrHom rfl h2).hom ≫
      Limits.pullback.fst X.space.hom.hom (yoneda.map s) =
      Limits.pullback.fst X.space.hom.hom ((yoneda.map si) ≫ (yoneda.map (𝒰.f iU))) := by
    dsimp only [Limits.pullback.congrHom]
    dsimp only [Limits.pullback.map]
    change (Limits.pullback.lift
        (Limits.pullback.fst X.space.hom.hom ((yoneda.map si) ≫ (yoneda.map (𝒰.f iU))) ≫ 𝟙 _)
        (Limits.pullback.snd X.space.hom.hom ((yoneda.map si) ≫ (yoneda.map (𝒰.f iU))) ≫ 𝟙 _) _ ≫
      Limits.pullback.fst X.space.hom.hom (yoneda.map s)) = _
    calc
      _ = Limits.pullback.fst X.space.hom.hom ((yoneda.map si) ≫ (yoneda.map (𝒰.f iU))) ≫ 𝟙 _ :=
        Limits.pullback.lift_fst _ _ _
      _ = Limits.pullback.fst X.space.hom.hom ((yoneda.map si) ≫ (yoneda.map (𝒰.f iU))) := by simp
  have hIterFst : isoIterated.hom ≫
      Limits.pullback.fst X.space.hom.hom (yoneda.map s) =
      Limits.pullback.fst (Limits.pullback.snd X.space.hom.hom (yoneda.map (𝒰.f iU)))
        (yoneda.map si) ≫ Limits.pullback.fst X.space.hom.hom (yoneda.map (𝒰.f iU)) := by
    change ((Limits.pullbackLeftPullbackSndIso X.space.hom.hom (yoneda.map (𝒰.f iU))
        (yoneda.map si)).hom ≫ (Limits.pullback.congrHom rfl h2).hom) ≫
      Limits.pullback.fst X.space.hom.hom (yoneda.map s) = _
    calc
      _ = (Limits.pullbackLeftPullbackSndIso X.space.hom.hom (yoneda.map (𝒰.f iU))
          (yoneda.map si)).hom ≫
            ((Limits.pullback.congrHom rfl h2).hom ≫
              Limits.pullback.fst X.space.hom.hom (yoneda.map s)) :=
        Category.assoc _ _ _
      _ = (Limits.pullbackLeftPullbackSndIso X.space.hom.hom (yoneda.map (𝒰.f iU))
          (yoneda.map si)).hom ≫
            Limits.pullback.fst X.space.hom.hom
              ((yoneda.map si) ≫ (yoneda.map (𝒰.f iU))) :=
        congrArg (fun g =>
          (Limits.pullbackLeftPullbackSndIso X.space.hom.hom (yoneda.map (𝒰.f iU))
            (yoneda.map si)).hom ≫ g) hCongFst
      _ = Limits.pullback.fst
          (Limits.pullback.snd X.space.hom.hom (yoneda.map (𝒰.f iU))) (yoneda.map si) ≫
            Limits.pullback.fst X.space.hom.hom (yoneda.map (𝒰.f iU)) :=
        Limits.pullbackLeftPullbackSndIso_hom_fst _ _ _
  have hChartFst : isoChart.hom ≫
      Limits.pullback.fst (Limits.pullback.snd X.space.hom.hom (yoneda.map (𝒰.f iU)))
        (yoneda.map si) =
      Limits.pullback.fst (yoneda.map P0.toBase) (yoneda.map si) ≫ e0.inv := by
    dsimp only [isoChart]
    rw [asIso_hom]
    dsimp only [Limits.pullback.map]
    change (Limits.pullback.lift
        (Limits.pullback.fst (yoneda.map P0.toBase) (yoneda.map si) ≫ e0.inv)
        (Limits.pullback.snd (yoneda.map P0.toBase) (yoneda.map si) ≫ 𝟙 _) _ ≫
      Limits.pullback.fst (Limits.pullback.snd X.space.hom.hom (yoneda.map (𝒰.f iU)))
        (yoneda.map si)) = _
    exact Limits.pullback.lift_fst _ _ _
  have hBase : e.hom ≫ (X.pullback s).space.hom.hom = yoneda.map P.toBase := by
    change (PreservesPullback.iso yoneda P0.toBase si).hom ≫
        (isoChart.hom ≫ isoIterated.hom) ≫
        Limits.pullback.snd X.space.hom.hom (yoneda.map s) =
      yoneda.map (Limits.pullback.snd P0.toBase si)
    calc
      _ = (PreservesPullback.iso yoneda P0.toBase si).hom ≫
          (isoChart.hom ≫ (isoIterated.hom ≫
            Limits.pullback.snd X.space.hom.hom (yoneda.map s))) := by
        rw [Category.assoc]
      _ = (PreservesPullback.iso yoneda P0.toBase si).hom ≫
          (isoChart.hom ≫ Limits.pullback.snd
            (Limits.pullback.snd X.space.hom.hom (yoneda.map (𝒰.f iU))) (yoneda.map si)) := by
        rw [hIter]
      _ = (PreservesPullback.iso yoneda P0.toBase si).hom ≫
          Limits.pullback.snd (yoneda.map P0.toBase) (yoneda.map si) := by
        rw [hChart]
      _ = yoneda.map (Limits.pullback.snd P0.toBase si) := by
        rw [PreservesPullback.iso_hom_snd]
  have h :
      ∃ (P : PointedPrestableFamily (Spec (.of K)) r)
        (e : yoneda.obj P.total ≅ (X.pullback s).space.left.obj),
        e.hom ≫ (X.pullback s).space.hom.hom = yoneda.map P.toBase ∧
          ∀ i, yoneda.map (P.marking i) ≫ e.hom = ((X.pullback s).marking i).hom := by
    refine ⟨P, e, hBase, ?_⟩
    intro i
    apply Limits.pullback.hom_ext
    · have hEfst : e.hom ≫
          Limits.pullback.fst X.space.hom.hom (yoneda.map s) =
          yoneda.map (Limits.pullback.fst P0.toBase si) ≫
            (e0.inv ≫ Limits.pullback.fst X.space.hom.hom (yoneda.map (𝒰.f iU))) := by
        change ((PreservesPullback.iso yoneda P0.toBase si).hom ≫
            (isoChart.hom ≫ isoIterated.hom)) ≫
              Limits.pullback.fst X.space.hom.hom (yoneda.map s) = _
        have hChartFstComp : isoChart.hom ≫
            (Limits.pullback.fst
              (Limits.pullback.snd X.space.hom.hom (yoneda.map (𝒰.f iU)))
              (yoneda.map si) ≫
                Limits.pullback.fst X.space.hom.hom (yoneda.map (𝒰.f iU))) =
            (Limits.pullback.fst (yoneda.map P0.toBase) (yoneda.map si) ≫ e0.inv) ≫
              Limits.pullback.fst X.space.hom.hom (yoneda.map (𝒰.f iU)) := by
          calc
            _ = (isoChart.hom ≫
                  Limits.pullback.fst
                    (Limits.pullback.snd X.space.hom.hom (yoneda.map (𝒰.f iU)))
                    (yoneda.map si)) ≫
                  Limits.pullback.fst X.space.hom.hom (yoneda.map (𝒰.f iU)) :=
              (Category.assoc _ _ _).symm
            _ = (Limits.pullback.fst (yoneda.map P0.toBase) (yoneda.map si) ≫ e0.inv) ≫
                  Limits.pullback.fst X.space.hom.hom (yoneda.map (𝒰.f iU)) :=
              congrArg (fun f => f ≫ Limits.pullback.fst X.space.hom.hom
                (yoneda.map (𝒰.f iU))) hChartFst
        calc
          _ = (PreservesPullback.iso yoneda P0.toBase si).hom ≫
              (isoChart.hom ≫ (isoIterated.hom ≫
                Limits.pullback.fst X.space.hom.hom (yoneda.map s))) := by
              simp only [Category.assoc]
          _ = (PreservesPullback.iso yoneda P0.toBase si).hom ≫
              (isoChart.hom ≫
                (Limits.pullback.fst
                  (Limits.pullback.snd X.space.hom.hom (yoneda.map (𝒰.f iU)))
                  (yoneda.map si) ≫
                    Limits.pullback.fst X.space.hom.hom (yoneda.map (𝒰.f iU)))) := by
              rw [hIterFst]
          _ = (PreservesPullback.iso yoneda P0.toBase si).hom ≫
              ((Limits.pullback.fst (yoneda.map P0.toBase) (yoneda.map si) ≫ e0.inv) ≫
                Limits.pullback.fst X.space.hom.hom (yoneda.map (𝒰.f iU))) :=
              congrArg (fun f => (PreservesPullback.iso yoneda P0.toBase si).hom ≫ f)
                hChartFstComp
          _ = ((PreservesPullback.iso yoneda P0.toBase si).hom ≫
                Limits.pullback.fst (yoneda.map P0.toBase) (yoneda.map si)) ≫
                (e0.inv ≫ Limits.pullback.fst X.space.hom.hom (yoneda.map (𝒰.f iU))) := by
              simp only [Category.assoc]
          _ = yoneda.map (Limits.pullback.fst P0.toBase si) ≫
                (e0.inv ≫ Limits.pullback.fst X.space.hom.hom (yoneda.map (𝒰.f iU))) := by
              rw [PreservesPullback.iso_hom_fst]
      have hPmark : yoneda.map (P.marking i) ≫
          yoneda.map (Limits.pullback.fst P0.toBase si) =
          yoneda.map si ≫ yoneda.map (P0.marking i) := by
        change yoneda.map
            (Limits.pullback.lift (si ≫ P0.marking i) (𝟙 (Spec (.of K))) _) ≫
              yoneda.map (Limits.pullback.fst P0.toBase si) = _
        rw [← CategoryTheory.Functor.map_comp, Limits.pullback.lift_fst,
          CategoryTheory.Functor.map_comp]
      have hm0' : yoneda.map (P0.marking i) ≫
          (e0.inv ≫ Limits.pullback.fst X.space.hom.hom (yoneda.map (𝒰.f iU))) =
          yoneda.map (𝒰.f iU) ≫ (X.marking i).hom := by
        exact (Category.assoc _ _ _).symm.trans (hm0 i)
      have hPullMark : yoneda.map s ≫ (X.marking i).hom =
          ((X.pullback s).marking i).hom ≫
            Limits.pullback.fst X.space.hom.hom (Spaces.AlgSpace.ofScheme.map s).hom := by
        symm
        change Limits.pullback.lift
            ((Spaces.AlgSpace.ofScheme.map s ≫ X.marking i).hom) (𝟙 _) _ ≫
            Limits.pullback.fst X.space.hom.hom (Spaces.AlgSpace.ofScheme.map s).hom = _
        exact Limits.pullback.lift_fst _ _ _
      have hMarking : yoneda.map (P.marking i) ≫ e.hom ≫
          Limits.pullback.fst X.space.hom.hom (yoneda.map s) =
          yoneda.map s ≫ (X.marking i).hom := by
        calc
          yoneda.map (P.marking i) ≫ e.hom ≫
              Limits.pullback.fst X.space.hom.hom (yoneda.map s) =
              yoneda.map (P.marking i) ≫
                (yoneda.map (Limits.pullback.fst P0.toBase si) ≫
                  (e0.inv ≫ Limits.pullback.fst X.space.hom.hom (yoneda.map (𝒰.f iU)))) := by
            calc
              _ = yoneda.map (P.marking i) ≫
                    (e.hom ≫ Limits.pullback.fst X.space.hom.hom (yoneda.map s)) :=
                Category.assoc _ _ _
              _ = _ := congrArg (fun f => yoneda.map (P.marking i) ≫ f) hEfst
          _ = yoneda.map si ≫
                (yoneda.map (P0.marking i) ≫
                  (e0.inv ≫ Limits.pullback.fst X.space.hom.hom (yoneda.map (𝒰.f iU)))) := by
            calc
              _ = (yoneda.map (P.marking i) ≫
                    yoneda.map (Limits.pullback.fst P0.toBase si)) ≫
                    (e0.inv ≫ Limits.pullback.fst X.space.hom.hom (yoneda.map (𝒰.f iU))) :=
                (Category.assoc _ _ _).symm
              _ = (yoneda.map si ≫ yoneda.map (P0.marking i)) ≫
                    (e0.inv ≫ Limits.pullback.fst X.space.hom.hom (yoneda.map (𝒰.f iU))) :=
                congrArg (fun f => f ≫ (e0.inv ≫
                  Limits.pullback.fst X.space.hom.hom (yoneda.map (𝒰.f iU)))) hPmark
              _ = yoneda.map si ≫
                    (yoneda.map (P0.marking i) ≫
                      (e0.inv ≫ Limits.pullback.fst X.space.hom.hom (yoneda.map (𝒰.f iU)))) :=
                Category.assoc _ _ _
          _ = yoneda.map si ≫
                (yoneda.map (𝒰.f iU) ≫ (X.marking i).hom) :=
            congrArg (fun f => yoneda.map si ≫ f) hm0'
          _ = yoneda.map s ≫ (X.marking i).hom := by
            calc
              _ = (yoneda.map si ≫ yoneda.map (𝒰.f iU)) ≫ (X.marking i).hom :=
                (Category.assoc _ _ _).symm
              _ = yoneda.map s ≫ (X.marking i).hom :=
                congrArg (fun f => f ≫ (X.marking i).hom) h2
      exact hMarking.trans hPullMark
    · have hBaseAlg : e.hom ≫ (X.pullback s).space.hom.hom =
          (Spaces.AlgSpace.ofScheme.map P.toBase).hom := by
        simpa only [Spaces.AlgSpace.ofScheme_map_hom] using hBase
      have hLeft : (yoneda.map (P.marking i) ≫ e.hom) ≫
          (X.pullback s).space.hom.hom =
          𝟙 (Spaces.AlgSpace.ofScheme.obj (Spec (.of K))).obj := by
        change ((Spaces.AlgSpace.ofScheme.map (P.marking i)).hom ≫ e.hom) ≫
          (X.pullback s).space.hom.hom = _
        calc
          _ = (Spaces.AlgSpace.ofScheme.map (P.marking i)).hom ≫
                (e.hom ≫ (X.pullback s).space.hom.hom) :=
              Category.assoc _ _ _
          _ = (Spaces.AlgSpace.ofScheme.map (P.marking i)).hom ≫
                (Spaces.AlgSpace.ofScheme.map P.toBase).hom :=
              congrArg (fun f => (Spaces.AlgSpace.ofScheme.map (P.marking i)).hom ≫ f)
                hBaseAlg
          _ = (Spaces.AlgSpace.ofScheme.map (P.marking i) ≫
                Spaces.AlgSpace.ofScheme.map P.toBase).hom := by
              rw [← CategoryTheory.ObjectProperty.FullSubcategory.comp_hom]
          _ = (Spaces.AlgSpace.ofScheme.map (P.marking i ≫ P.toBase)).hom := by
              rw [← CategoryTheory.Functor.map_comp]
          _ = InducedCategory.Hom.hom
                (𝟙 (Spaces.AlgSpace.ofScheme.obj (Spec (.of K)))) := by
              rw [P.marking_comp_toBase, CategoryTheory.Functor.map_id]
          _ = 𝟙 (Spaces.AlgSpace.ofScheme.obj (Spec (.of K))).obj :=
              rfl
      have hRight : ((X.pullback s).marking i).hom ≫
          (X.pullback s).space.hom.hom =
          𝟙 (Spaces.AlgSpace.ofScheme.obj (Spec (.of K))).obj := by
        simpa only [CategoryTheory.ObjectProperty.FullSubcategory.comp_hom,
          CategoryTheory.ObjectProperty.FullSubcategory.id_hom] using
          congrArg InducedCategory.Hom.hom ((X.pullback s).marking_comp_hom i)
      exact hLeft.trans hRight.symm
  exact h

end HodgeAtoms.Stack
