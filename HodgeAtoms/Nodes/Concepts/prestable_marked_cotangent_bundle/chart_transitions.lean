module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_bundle.schematic_chart
public import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_bundle.descent

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.Concepts

namespace HodgeAtoms.Stack

universe u

/-- On all schematic charts the cotangent line has canonical pullback isomorphisms.
Their composition law holds even when the maps of total spaces are chosen separately. -/
@[blueprint "HodgeAtoms.Stack.markedCotangentChartTransitions"]
theorem markedCotangentChartTransitions {S : Scheme.{u}} {n : ℕ}
    (F : MarkedCurveFamily S n) (i : Fin n) :
    let L := fun A : MarkedCotangentChart F =>
      gwMarkedSectionCotangentLine A.P.toBase (A.P.marking i)
    ∃ τ : ∀ (A B : MarkedCotangentChart F) (g : A.U ⟶ B.U), g ≫ B.f = A.f →
        ((Scheme.Modules.pullback g).obj (L B) ≅ L A),
      (∀ (A B : MarkedCotangentChart F) (g : A.U ⟶ B.U) (hg : g ≫ B.f = A.f)
        (φ : A.P.total ⟶ B.P.total) (_ : yoneda.map φ ≫ B.c = A.c)
        (hb : φ ≫ B.P.toBase = A.P.toBase ≫ g)
        (hm : A.P.marking i ≫ φ = g ≫ B.P.marking i),
        (τ A B g hg).hom = schemeSectionCotangentPullback B.P.toBase (B.P.marking i)
          A.P.toBase (A.P.marking i) g φ g hb hm) ∧
      (∀ A, (τ A A (𝟙 _) (Category.id_comp _)).hom =
        (Scheme.Modules.pullbackId A.U).hom.app (L A)) ∧
      (∀ (A B C : MarkedCotangentChart F) (g : A.U ⟶ B.U) (k : B.U ⟶ C.U)
        (hg : g ≫ B.f = A.f) (hk : k ≫ C.f = B.f) (hgk : (g ≫ k) ≫ C.f = A.f),
        (τ A C (g ≫ k) hgk).hom =
          (Scheme.Modules.pullbackComp g k).inv.app (L C) ≫
            (Scheme.Modules.pullback g).map (τ B C k hk).hom ≫ (τ A B g hg).hom) := by
  intro L
  choose φ hc hp hm hu using fun (A B : MarkedCotangentChart F) (g : A.U ⟶ B.U)
    (hg : g ≫ B.f = A.f) => markedCotangentChartLift A B g hg
  let τ (A B : MarkedCotangentChart F) (g : A.U ⟶ B.U) (hg : g ≫ B.f = A.f) :
      (Scheme.Modules.pullback g).obj (L B) ≅ L A := by
    have := schemeSectionCotangentPullback_isIso_of_isPullback B.P.toBase (B.P.marking i)
      A.P.toBase (A.P.marking i) g (φ A B g hg) g (hp A B g hg).w (hm A B g hg i) (hp A B g hg)
    exact asIso (schemeSectionCotangentPullback _ _ _ _ _ _ _ (hp A B g hg).w (hm A B g hg i))
  have hτ (A B : MarkedCotangentChart F) (g : A.U ⟶ B.U) (hg : g ≫ B.f = A.f)
      (ψ : A.P.total ⟶ B.P.total) (hψ : yoneda.map ψ ≫ B.c = A.c)
      (hb : ψ ≫ B.P.toBase = A.P.toBase ≫ g) (hmark : A.P.marking i ≫ ψ = g ≫ B.P.marking i) :
      (τ A B g hg).hom = schemeSectionCotangentPullback B.P.toBase (B.P.marking i)
        A.P.toBase (A.P.marking i) g ψ g hb hmark := by
    obtain rfl := hu A B g hg ψ hψ hb
    rfl
  refine ⟨τ, hτ, ?_, ?_⟩
  · intro A
    rw [hτ A A (𝟙 _) (Category.id_comp _) (𝟙 _) (by simp) (by simp) (by simp), schemeSectionCotangentPullback_id]
  · intro A B C g k hg hk hgk
    have hb := ((hp A B g hg).paste_horiz (hp B C k hk)).w
    have hmark : A.P.marking i ≫ φ A B g hg ≫ φ B C k hk = (g ≫ k) ≫ C.P.marking i := by
      rw [← Category.assoc, hm, Category.assoc, hm, Category.assoc]
    have hcomp : yoneda.map (φ A B g hg ≫ φ B C k hk) ≫ C.c = A.c := by
      erw [Functor.map_comp, Category.assoc, hc, hc]
    rw [hτ A C _ hgk _ hcomp hb hmark,
      hτ A B g hg _ (hc A B g hg) (hp A B g hg).w (hm A B g hg i),
      hτ B C k hk _ (hc B C k hk) (hp B C k hk).w (hm B C k hk i)]
    exact schemeSectionCotangentPullback_comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hb hmark

end HodgeAtoms.Stack
