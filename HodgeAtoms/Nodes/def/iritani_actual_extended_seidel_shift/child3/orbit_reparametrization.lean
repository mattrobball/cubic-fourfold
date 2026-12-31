module

public import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_fibers_public.act_api2.api

public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
namespace HodgeAtoms
open Stack

/-- Change of orbit parameter modulo the stabilizer of the initial map. -/
theorem seidelOrbitReparametrization {S Y : Scheme.{0}} {sY : Y ⟶ S}
    {G : (Over S)ᵒᵖ ⥤ GrpCat.{0}} (A : TargetPresheafAction sY G) (n : ℕ)
    {U D : Over S} (q : D ⟶ U) (a : D ⟶ D) (ha : a ≫ q = q)
    (ξ : MarkedMapObject sY U.hom n) (η : MarkedMapObject sY D.hom n)
    (t g : G.obj (op D)) (h : G.obj (op U))
    (e : Nonempty (η ≅ (markedMapPostcompAct A n D t).obj
      ((markedMapPull sY n q).obj ξ)))
    (eh : Nonempty ((markedMapPostcompAct A n U h).obj ξ ≅ ξ))
    (hg : g * t = G.map a.op t * G.map q.op h) :
    Nonempty ((markedMapPostcompAct A n D g).obj η ≅ (markedMapPull sY n a).obj η) := by
  obtain ⟨f⟩ := e
  obtain ⟨l⟩ := eh
  let P := markedMapPull sY n q
  let Q := markedMapPull sY n a
  let M := markedMapPostcompAct A n D
  have stabilizes : (M (G.map q.op h)).obj (P.obj ξ) ≅ P.obj ξ :=
    ((eqToIso (markedMapPostcompAct_pullback A n q h)).app ξ).symm ≪≫ P.mapIso l
  have fixed : P.obj ξ ≅ Q.obj (P.obj ξ) :=
    eqToIso (show P.obj ξ = (markedMapPull sY n (a ≫ q)).obj ξ by rw [ha] <;> rfl) ≪≫
      (markedMapPullComp sY n q a).app ξ
  have mul : M t ⋙ M g = M (G.map q.op h) ⋙ M (G.map a.op t) := by
    unfold M
    rw [← markedMapPostcompAct_mul, hg, markedMapPostcompAct_mul]
  exact ⟨(M g).mapIso f ≪≫ (eqToIso mul).app (P.obj ξ) ≪≫
    (M (G.map a.op t)).mapIso (stabilizes ≪≫ fixed) ≪≫
    ((eqToIso (markedMapPostcompAct_pullback A n a t)).app (P.obj ξ)).symm ≪≫
    Q.mapIso f.symm⟩
end HodgeAtoms
