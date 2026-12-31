module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_bundle.chart_transitions
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_projective_nodal_trace.koszulChart.frame.chain

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.Concepts
open Scheme.Modules

namespace HodgeAtoms.Stack

universe u

variable {S T : Scheme.{u}} {n : ℕ}

/-- An invertible module on a single family base and its compatible
identifications with all schematic marked cotangent lines. -/
structure MarkedCotangentChartLine (F : MarkedCurveFamily S n) (i : Fin n) where
  M : InvertibleSheaf S
  α : ∀ A : MarkedCotangentChart F, (Scheme.Modules.pullback A.f).obj M.obj ≅
    gwMarkedSectionCotangentLine A.P.toBase (A.P.marking i)
  natural : ∀ (A B : MarkedCotangentChart F) (g : A.U ⟶ B.U) (hg : g ≫ B.f = A.f)
    (φ : A.P.total ⟶ B.P.total) (_ : yoneda.map φ ≫ B.c = A.c)
    (hb : φ ≫ B.P.toBase = A.P.toBase ≫ g) (hm : A.P.marking i ≫ φ = g ≫ B.P.marking i),
    (pullbackComp g B.f ≪≫ pullbackCongr hg).hom.app M.obj ≫ (α A).hom =
      (Scheme.Modules.pullback g).map (α B).hom ≫
        schemeSectionCotangentPullback B.P.toBase (B.P.marking i)
          A.P.toBase (A.P.marking i) g φ g hb hm

/-- The marked cotangent on each family descends with its prescribed comparisons. -/
theorem markedCotangentChartLines (F : MarkedCurveFamily S n) (i : Fin n) :
    Nonempty (MarkedCotangentChartLine F i) := by
  obtain ⟨τ, ht, hi, hc⟩ := markedCotangentChartTransitions F i
  obtain ⟨M, α, h⟩ := markedCotangentChartEffective F _
    (fun A ↦ gwMarkedSectionCotangentLine_isInvertible_ofPointed A.P i) τ hi hc
  refine ⟨⟨M, α, ?_⟩⟩
  intro A B g hg φ he hb hm
  rw [← ht A B g hg φ he hb hm]
  exact (Category.assoc _ _ _).trans (h A B g hg)

/-- Any two compatible systems of comparisons on all the charts identify
the base modules. -/
theorem markedCotangentChartComparison {F : MarkedCurveFamily S n} {i : Fin n}
    (X : MarkedCotangentChartLine F i) (M : S.Modules) [M.IsQuasicoherent]
    (β : ∀ A : MarkedCotangentChart F, (Scheme.Modules.pullback A.f).obj M ≅
      gwMarkedSectionCotangentLine A.P.toBase (A.P.marking i))
    (hβ : ∀ (A B : MarkedCotangentChart F) (g : A.U ⟶ B.U) (hg : g ≫ B.f = A.f)
      (φ : A.P.total ⟶ B.P.total) (_ : yoneda.map φ ≫ B.c = A.c)
      (hb : φ ≫ B.P.toBase = A.P.toBase ≫ g) (hm : A.P.marking i ≫ φ = g ≫ B.P.marking i),
      (pullbackComp g B.f ≪≫ pullbackCongr hg).hom.app M ≫ (β A).hom =
        (Scheme.Modules.pullback g).map (β B).hom ≫
          schemeSectionCotangentPullback B.P.toBase (B.P.marking i)
            A.P.toBase (A.P.marking i) g φ g hb hm) :
    ∃ e : M ≅ X.M.obj, ∀ A : MarkedCotangentChart F,
      (Scheme.Modules.pullback A.f).map e.hom ≫ (X.α A).hom = (β A).hom := by
  have := X.M.property
  let m := fun A => β A ≪≫ (X.α A).symm
  suffices h : ∀ (R A : MarkedCotangentChart F) (a : R.U ⟶ A.U) (ha : a ≫ A.f = R.f),
      (Scheme.Modules.pullback a).map (m A).hom ≫
        (pullbackComp a A.f).hom.app X.M.obj ≫ (pullbackCongr ha).hom.app X.M.obj =
      (pullbackComp a A.f).hom.app M ≫ (pullbackCongr ha).hom.app M ≫ (m R).hom by
    obtain ⟨e, he⟩ := markedCotangentChartGlueIso F m h
    refine ⟨e, fun A => ?_⟩
    rw [he]
    simp [m]
  intro A B g hg
  obtain ⟨φ, he, hp, hm, -⟩ := markedCotangentChartLift A B g hg
  have h₁ := hβ A B g hg φ he hp.w (hm i)
  have h₂ := X.natural A B g hg φ he hp.w (hm i)
  rw [← Category.assoc ((pullbackComp g B.f).hom.app M)]
  change (Scheme.Modules.pullback g).map (m B).hom ≫
    (pullbackComp g B.f ≪≫ pullbackCongr hg).hom.app X.M.obj =
    (pullbackComp g B.f ≪≫ pullbackCongr hg).hom.app M ≫ (m A).hom
  apply (cancel_mono (X.α A).hom).mp
  rw [Category.assoc, h₂, Category.assoc _ (m A).hom, ← Functor.map_comp_assoc]
  simp only [m, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact h₁.symm

/-- A cartesian marked map between families identifies the base change of
the descended line with the descended line of the source. -/
theorem markedCotangentChartArrow {F : MarkedCurveFamily S n} {G : MarkedCurveFamily T n}
    {i : Fin n} (X : MarkedCotangentChartLine F i) (Y : MarkedCotangentChartLine G i)
    (f : S ⟶ T) (c : F.space.left.obj ⟶ G.space.left.obj)
    (hc : IsPullback c F.space.hom.hom G.space.hom.hom (yoneda.map f))
    (hm : ∀ j, (F.marking j).hom ≫ c = yoneda.map f ≫ (G.marking j).hom) :
    ∃ e : (Scheme.Modules.pullback f).obj Y.M.obj ≅ X.M.obj,
      ∀ (A : MarkedCotangentChart F) (q : A.U ⟶ T) (hq : A.f ≫ f = q)
        (d : yoneda.obj A.P.total ⟶ G.space.left.obj) (_ : A.c ≫ c = d)
        (h : IsPullback d (yoneda.map A.P.toBase) G.space.hom.hom (yoneda.map q))
        (k : ∀ j, yoneda.map (A.P.marking j) ≫ d = yoneda.map q ≫ (G.marking j).hom),
        (Scheme.Modules.pullback A.f).map e.hom ≫ (X.α A).hom =
          (pullbackComp A.f f ≪≫ pullbackCongr hq).hom.app Y.M.obj ≫
            (Y.α ⟨A.U, q, A.P, d, h, k⟩).hom := by
  let P (A : MarkedCotangentChart F) : MarkedCotangentChart G :=
    ⟨A.U, A.f ≫ f, A.P, A.c ≫ c, by rw [Functor.map_comp]; exact A.cart.paste_horiz hc,
      fun j => by erw [← Category.assoc, A.marks, Category.assoc, hm,
        Functor.map_comp, Category.assoc]⟩
  let β (A : MarkedCotangentChart F) :=
    (pullbackComp A.f f).app Y.M.obj ≪≫ Y.α (P A)
  have := Y.M.property
  have hn (A B : MarkedCotangentChart F) (g : A.U ⟶ B.U) (hg : g ≫ B.f = A.f)
      (φ : A.P.total ⟶ B.P.total) (he : yoneda.map φ ≫ B.c = A.c)
      (hb : φ ≫ B.P.toBase = A.P.toBase ≫ g) (hu : A.P.marking i ≫ φ = g ≫ B.P.marking i) :
      (pullbackComp g B.f ≪≫ pullbackCongr hg).hom.app
          ((Scheme.Modules.pullback f).obj Y.M.obj) ≫ (β A).hom =
        (Scheme.Modules.pullback g).map (β B).hom ≫
          schemeSectionCotangentPullback B.P.toBase (B.P.marking i)
            A.P.toBase (A.P.marking i) g φ g hb hu := by
    have hg' : g ≫ B.f ≫ f = A.f ≫ f := by rw [← Category.assoc, hg]
    have he' : yoneda.map φ ≫ (P B).c = (P A).c := (Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ c) he)
    have H := Y.natural (P A) (P B) g hg' φ he' hb hu
    have I := HodgeAtoms.pullbackComp_congr_assoc g B.f f hg rfl hg' rfl Y.M.obj
    simp only [pullbackCongr, eqToIso_refl, Iso.trans_refl] at I
    dsimp only [β, Iso.trans_hom, Iso.app_hom]
    rw [Functor.map_comp, Category.assoc, ← Category.assoc (h := (Y.α (P A)).hom)]
    erw [← I, Category.assoc ((Scheme.Modules.pullback g).map ((pullbackComp B.f f).hom.app Y.M.obj)), H]
    all_goals rfl
  obtain ⟨e, he⟩ := markedCotangentChartComparison X _ β hn
  refine ⟨e, ?_⟩
  intro A q hq d hd h k
  subst q d
  rw [he]
  simp only [pullbackCongr, eqToIso_refl, Iso.trans_refl]
  rfl

end HodgeAtoms.Stack
