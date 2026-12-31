module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».general_analytic_line_bundle_of_invertible_sheaf.api
public import TauCeti.Geometry.Manifold.Complex.StructureSheaf.Basic
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import TauCeti.AlgebraicGeometry.LineBundle.Basic

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open TopologicalSpace.Opens
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- Sections of the evaluated analytic line bundle that satisfy the chart-coordinate formula of
`generalAnalyticLineBundle_evaluateSection` are unique, and the formula is compatible with
restriction, addition and the scalar action of `φ`. -/
@[blueprint "analytic_bundle_iso_evaluation_laws"]
theorem generalAnalyticLineBundle_evaluateSection_laws
    (Y : Over (Spec ↧ℂ)) (d : ℕ) [SmoothOfRelativeDimension d Y.hom]
    (N : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.left)
    (a : TopCat.of (ComplexPoint Y) ⟶ Y.left.toTopCat)
    (ha : ∀ z, a z = Point.underlying (Point.map (𝟙 Y) z))
    [hSite : (Opens.map a).IsContinuous
      (Opens.grothendieckTopology Y.left)
      (Opens.grothendieckTopology (ComplexPoint Y))]
    (φ : Y.left.ringCatSheaf ⟶
      ((Opens.map a).sheafPushforwardContinuous RingCat
        (Opens.grothendieckTopology Y.left)
        (Opens.grothendieckTopology (ComplexPoint Y))).obj
          ((sheafCompose _ (forget₂ CommRingCat RingCat)).obj
            (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) (ComplexPoint Y))))
    (hφ : ∀ (U : Y.left.Opens) (s : Γ(Y.left, U))
      (z : ComplexPoint Y) (hz : a z ∈ U),
      TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin d → ℂ) (ComplexPoint Y)
        (op ((Opens.map a).obj U)) (φ.hom.app (op U) s) ⟨z, hz⟩ =
        Point.evaluate U s (Point.map (𝟙 Y) z)) :
    let t := TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible N.obj
    let coordLaw (U : Y.left.Opens) (s : Γ(N.obj, U))
        (σ : (z : ((Opens.map a).obj U)) → (generalAnalyticLineBundle Y N).Fiber z.1) : Prop :=
      ∀ (i : t.I) (z : ((Opens.map a).obj U))
        (_hi : z.1 ∈ (generalAnalyticLineBundle Y N).baseSet i),
        (((generalAnalyticLineBundle Y N).localTriv i)
          (Bundle.TotalSpace.mk' ℂ z.1 (σ z))).2 =
        Point.evaluate (U ⊓ t.X i)
          (Scheme.Modules.trivializationCoordinate N.obj (t.iso i) (infLERight U (t.X i))
            (N.obj.presheaf.map (infLELeft U (t.X i)).op s))
          (Point.map (𝟙 Y) z.1)
    (∀ (U : Y.left.Opens) (s : Γ(N.obj, U))
        (σ σ' : (z : ((Opens.map a).obj U)) → (generalAnalyticLineBundle Y N).Fiber z.1),
        coordLaw U s σ → coordLaw U s σ' → σ = σ') ∧
    (∀ (U V : Y.left.Opens) (hVU : V ≤ U) (s : Γ(N.obj, U))
        (σ : (z : ((Opens.map a).obj U)) → (generalAnalyticLineBundle Y N).Fiber z.1),
        coordLaw U s σ →
        coordLaw V (N.obj.presheaf.map (homOfLE hVU).op s)
          (fun z => σ ⟨z.1, hVU z.2⟩)) ∧
    (∀ (U : Y.left.Opens) (s t : Γ(N.obj, U))
        (σs σt σsum :
          (z : ((Opens.map a).obj U)) → (generalAnalyticLineBundle Y N).Fiber z.1),
        coordLaw U s σs → coordLaw U t σt → coordLaw U (s + t) σsum →
        ∀ z, σsum z = σs z + σt z) ∧
    (∀ (U : Y.left.Opens) (f : Γ(Y.left, U)) (s : Γ(N.obj, U))
        (σs σfs : (z : ((Opens.map a).obj U)) → (generalAnalyticLineBundle Y N).Fiber z.1),
        coordLaw U s σs → coordLaw U (f • s) σfs →
        ∀ z, σfs z =
          TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin d → ℂ) (ComplexPoint Y)
            (op ((Opens.map a).obj U)) (φ.hom.app (op U) f) z • σs z) := by
  let t := TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible N.obj
  let coordLaw (U : Y.left.Opens) (s : Γ(N.obj, U))
      (σ : (z : ((Opens.map a).obj U)) → (generalAnalyticLineBundle Y N).Fiber z.1) : Prop :=
    ∀ (i : t.I) (z : ((Opens.map a).obj U))
      (_hi : z.1 ∈ (generalAnalyticLineBundle Y N).baseSet i),
      (((generalAnalyticLineBundle Y N).localTriv i)
        (Bundle.TotalSpace.mk' ℂ z.1 (σ z))).2 =
      Point.evaluate (U ⊓ t.X i)
        (Scheme.Modules.trivializationCoordinate N.obj (t.iso i) (infLERight U (t.X i))
          (N.obj.presheaf.map (infLELeft U (t.X i)).op s))
        (Point.map (𝟙 Y) z.1)
  change
    (∀ (U : Y.left.Opens) (s : Γ(N.obj, U))
        (σ σ' : (z : ((Opens.map a).obj U)) → (generalAnalyticLineBundle Y N).Fiber z.1),
        coordLaw U s σ → coordLaw U s σ' → σ = σ') ∧
    (∀ (U V : Y.left.Opens) (hVU : V ≤ U) (s : Γ(N.obj, U))
        (σ : (z : ((Opens.map a).obj U)) → (generalAnalyticLineBundle Y N).Fiber z.1),
        coordLaw U s σ →
        coordLaw V (N.obj.presheaf.map (homOfLE hVU).op s)
          (fun z => σ ⟨z.1, hVU z.2⟩)) ∧
    (∀ (U : Y.left.Opens) (s t : Γ(N.obj, U))
        (σs σt σsum :
          (z : ((Opens.map a).obj U)) → (generalAnalyticLineBundle Y N).Fiber z.1),
        coordLaw U s σs → coordLaw U t σt → coordLaw U (s + t) σsum →
        ∀ z, σsum z = σs z + σt z) ∧
    (∀ (U : Y.left.Opens) (f : Γ(Y.left, U)) (s : Γ(N.obj, U))
        (σs σfs : (z : ((Opens.map a).obj U)) → (generalAnalyticLineBundle Y N).Fiber z.1),
        coordLaw U s σs → coordLaw U (f • s) σfs →
        ∀ z, σfs z =
          TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin d → ℂ) (ComplexPoint Y)
            (op ((Opens.map a).obj U)) (φ.hom.app (op U) f) z • σs z)
  -- A chart coordinate determines the fibre, because the trivialization is linear.
  have fiber_of_coord {U : Y.left.Opens} {z : ((Opens.map a).obj U)} {i : t.I}
      (hbase : z.1 ∈ (generalAnalyticLineBundle Y N).baseSet i)
      {v w : (generalAnalyticLineBundle Y N).Fiber z.1}
      (hv :
        (((generalAnalyticLineBundle Y N).localTriv i)
          (Bundle.TotalSpace.mk' ℂ z.1 v)).2 =
        (((generalAnalyticLineBundle Y N).localTriv i)
          (Bundle.TotalSpace.mk' ℂ z.1 w)).2) :
      v = w := by
    let e := (generalAnalyticLineBundle Y N).localTriv i
    have hle :
        e.linearEquivAt ℂ z.1 hbase v = e.linearEquivAt ℂ z.1 hbase w := by
      change (e ⟨z.1, v⟩).2 = (e ⟨z.1, w⟩).2
      exact hv
    exact (e.linearEquivAt ℂ z.1 hbase).injective hle
  -- Every complex point of a chart domain lies over the algebraic chart open.
  have mem_overOpen_chart {U : Y.left.Opens} (z : ((Opens.map a).obj U)) (i : t.I)
      (hbase : z.1 ∈ (generalAnalyticLineBundle Y N).baseSet i) :
      Point.map (𝟙 Y) z.1 ∈ Point.overOpen (U ⊓ t.X i) := by
    rw [Point.map_id]
    have hU : z.1.underlying ∈ U := by
      have hz : a z.1 ∈ U := z.2
      rwa [ha, Point.map_id] at hz
    have hX : z.1.underlying ∈ t.X i := by
      rw [generalAnalyticLineBundle_baseSet, Point.overOpen] at hbase
      exact hbase
    rw [Point.overOpen]
    exact ⟨hU, hX⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro U s σ σ' hσ hσ'
    funext z
    obtain ⟨i, hi⟩ :=
      ((Opens.coversTop_iff (Y.left : Type _) t.X).mp t.coversTop).exists_mem z.1.underlying
    have hbase : z.1 ∈ (generalAnalyticLineBundle Y N).baseSet i := by
      rw [generalAnalyticLineBundle_baseSet]
      simpa [Point.overOpen] using hi
    exact fiber_of_coord hbase ((hσ i z hbase).trans (hσ' i z hbase).symm)
  · intro U V hVU s σ hσ i z hbase
    -- The restricted section has the same fibre, so the same chart coordinate.
    have hUbase : (⟨z.1, hVU z.2⟩ : ((Opens.map a).obj U)).1 ∈
        (generalAnalyticLineBundle Y N).baseSet i := hbase
    have hσU := hσ i ⟨z.1, hVU z.2⟩ hUbase
    -- Algebraic coordinates agree after restriction to `V ⊓ X i`.
    have hle : V ⊓ t.X i ≤ U ⊓ t.X i := inf_le_inf_right (t.X i) hVU
    let jW : (V ⊓ t.X i) ⟶ (U ⊓ t.X i) := homOfLE hle
    have hsec : N.obj.presheaf.map jW.op
          (N.obj.presheaf.map (infLELeft U (t.X i)).op s) =
        N.obj.presheaf.map (infLELeft V (t.X i)).op
          (N.obj.presheaf.map (homOfLE hVU).op s) := by
      have hhom : jW ≫ infLELeft U (t.X i) =
          infLELeft V (t.X i) ≫ homOfLE hVU := Subsingleton.elim _ _
      calc
        N.obj.presheaf.map jW.op (N.obj.presheaf.map (infLELeft U (t.X i)).op s)
            = (N.obj.presheaf.map (infLELeft U (t.X i)).op ≫ N.obj.presheaf.map jW.op) s := by
              rw [← ConcreteCategory.comp_apply]
        _ = N.obj.presheaf.map ((infLELeft U (t.X i)).op ≫ jW.op) s := by
              rw [← Functor.map_comp]
        _ = N.obj.presheaf.map (jW ≫ infLELeft U (t.X i)).op s := by
              rw [← op_comp]
        _ = N.obj.presheaf.map (infLELeft V (t.X i) ≫ homOfLE hVU).op s := by
              rw [hhom]
        _ = N.obj.presheaf.map ((homOfLE hVU).op ≫ (infLELeft V (t.X i)).op) s := by
              rw [op_comp]
        _ = (N.obj.presheaf.map (homOfLE hVU).op ≫
              N.obj.presheaf.map (infLELeft V (t.X i)).op) s := by
              rw [Functor.map_comp]
        _ = N.obj.presheaf.map (infLELeft V (t.X i)).op
              (N.obj.presheaf.map (homOfLE hVU).op s) := by
              rw [ConcreteCategory.comp_apply]
    have htri : jW ≫ infLERight U (t.X i) = infLERight V (t.X i) := Subsingleton.elim _ _
    have hcoord := Scheme.Modules.trivializationCoordinate_map N.obj (t.iso i)
      (infLERight U (t.X i)) jW
      (N.obj.presheaf.map (infLELeft U (t.X i)).op s)
    rw [htri, hsec] at hcoord
    have hmem : Point.map (𝟙 Y) z.1 ∈ Point.overOpen (V ⊓ t.X i) :=
      mem_overOpen_chart z i hbase
    have heval := Point.evaluate_res hle
      (Scheme.Modules.trivializationCoordinate N.obj (t.iso i) (infLERight U (t.X i))
        (N.obj.presheaf.map (infLELeft U (t.X i)).op s))
      (Point.map (𝟙 Y) z.1) hmem
    -- `homOfLE hle` is the inclusion `jW`.
    have hinc : homOfLE hle = jW := Subsingleton.elim _ _
    rw [hinc, ← hcoord] at heval
    -- The chart coordinate of the restricted section is the restricted algebraic coordinate.
    simpa using hσU.trans heval
  · intro U s tₛ σs σt σsum hs ht hsum z
    obtain ⟨i, hi⟩ :=
      ((Opens.coversTop_iff (Y.left : Type _) t.X).mp t.coversTop).exists_mem z.1.underlying
    have hbase : z.1 ∈ (generalAnalyticLineBundle Y N).baseSet i := by
      rw [generalAnalyticLineBundle_baseSet]
      simpa [Point.overOpen] using hi
    let e := (generalAnalyticLineBundle Y N).localTriv i
    let iL := infLELeft U (t.X i)
    let sW := N.obj.presheaf.map iL.op s
    let tW := N.obj.presheaf.map iL.op tₛ
    let sumW := N.obj.presheaf.map iL.op (s + tₛ)
    have hsumW : sumW = sW + tW :=
      map_add (ConcreteCategory.hom (N.obj.presheaf.map iL.op)) s tₛ
    let c := Scheme.Modules.trivializationCoordinate N.obj (t.iso i) (infLERight U (t.X i))
    have hc : c sumW = c sW + c tW := by
      rw [hsumW]
      exact map_add c sW tW
    have hmem : Point.map (𝟙 Y) z.1 ∈ Point.overOpen (U ⊓ t.X i) :=
      mem_overOpen_chart z i hbase
    let p : Point.OverOpen (U ⊓ t.X i) := ⟨Point.map (𝟙 Y) z.1, hmem⟩
    have heval : Point.evaluate (U ⊓ t.X i) (c sW + c tW) p.1 =
        Point.evaluate (U ⊓ t.X i) (c sW) p.1 +
          Point.evaluate (U ⊓ t.X i) (c tW) p.1 := by
      rw [← Point.evaluationHom_apply (z := p), ← Point.evaluationHom_apply (z := p),
        ← Point.evaluationHom_apply (z := p)]
      exact map_add (Point.evaluationHom (U ⊓ t.X i) p).hom (c sW) (c tW)
    have hlin := (e.linearEquivAt ℂ z.1 hbase).injective
    apply hlin
    rw [map_add (e.linearEquivAt ℂ z.1 hbase)]
    change (e ⟨z.1, σsum z⟩).2 = (e ⟨z.1, σs z⟩).2 + (e ⟨z.1, σt z⟩).2
    have hs' := hs i z hbase
    have ht' := ht i z hbase
    have hsum' := hsum i z hbase
    -- Coordinates of the three sections are the evaluated algebraic coordinates.
    simp only [Bundle.TotalSpace.mk'] at hs' ht' hsum'
    rw [hsum', hc, heval, hs', ht']
  · intro U f s σs σfs hs hfs z
    obtain ⟨i, hi⟩ :=
      ((Opens.coversTop_iff (Y.left : Type _) t.X).mp t.coversTop).exists_mem z.1.underlying
    have hbase : z.1 ∈ (generalAnalyticLineBundle Y N).baseSet i := by
      rw [generalAnalyticLineBundle_baseSet]
      simpa [Point.overOpen] using hi
    let e := (generalAnalyticLineBundle Y N).localTriv i
    let iL := infLELeft U (t.X i)
    let fW : Γ(Y.left, U ⊓ t.X i) := Y.left.presheaf.map iL.op f
    let sW := N.obj.presheaf.map iL.op s
    let fsW := N.obj.presheaf.map iL.op (f • s)
    have hfsW : fsW = fW • sW := by
      simp [fsW, fW, sW]
    let c := Scheme.Modules.trivializationCoordinate N.obj (t.iso i) (infLERight U (t.X i))
    have hc : c fsW = fW • c sW := by
      rw [hfsW]
      exact map_smul c fW sW
    have hc' : c fsW = fW * c sW := by
      rw [hc, smul_eq_mul]
    have hmem : Point.map (𝟙 Y) z.1 ∈ Point.overOpen (U ⊓ t.X i) :=
      mem_overOpen_chart z i hbase
    let p : Point.OverOpen (U ⊓ t.X i) := ⟨Point.map (𝟙 Y) z.1, hmem⟩
    have heval : Point.evaluate (U ⊓ t.X i) (fW * c sW) p.1 =
        Point.evaluate (U ⊓ t.X i) fW p.1 *
          Point.evaluate (U ⊓ t.X i) (c sW) p.1 := by
      rw [← Point.evaluationHom_apply (z := p), ← Point.evaluationHom_apply (z := p),
        ← Point.evaluationHom_apply (z := p)]
      exact map_mul (Point.evaluationHom (U ⊓ t.X i) p).hom fW (c sW)
    have hres : Point.evaluate U f p.1 =
        Point.evaluate (U ⊓ t.X i) (Y.left.presheaf.map (homOfLE (inf_le_left (b := t.X i))).op f)
          p.1 :=
      Point.evaluate_res (inf_le_left (b := t.X i)) f p.1 hmem
    have hinc : homOfLE (inf_le_left (a := U) (b := t.X i)) = iL := Subsingleton.elim _ _
    have hφz : TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin d → ℂ) (ComplexPoint Y)
        (op ((Opens.map a).obj U)) (φ.hom.app (op U) f) z =
        Point.evaluate U f (Point.map (𝟙 Y) z.1) := by
      simpa using hφ U f z.1 z.2
    have hscalar : Point.evaluate (U ⊓ t.X i) (c fsW) p.1 =
        TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin d → ℂ) (ComplexPoint Y)
          (op ((Opens.map a).obj U)) (φ.hom.app (op U) f) z *
        Point.evaluate (U ⊓ t.X i) (c sW) p.1 := by
      rw [hc', heval]
      have hfW : Point.evaluate (U ⊓ t.X i) fW p.1 = Point.evaluate U f p.1 := by
        rw [hres]
        simp [fW, hinc]
      have hp : p.1 = Point.map (𝟙 Y) z.1 := rfl
      rw [hfW, hφz, hp, Point.map_id]
    apply (e.linearEquivAt ℂ z.1 hbase).injective
    rw [map_smul (e.linearEquivAt ℂ z.1 hbase)]
    change (e ⟨z.1, σfs z⟩).2 =
      TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin d → ℂ) (ComplexPoint Y)
        (op ((Opens.map a).obj U)) (φ.hom.app (op U) f) z • (e ⟨z.1, σs z⟩).2
    have hs' := hs i z hbase
    have hfs' := hfs i z hbase
    simp only [Bundle.TotalSpace.mk'] at hs' hfs'
    rw [hfs', hscalar, hs']
    -- The chart coordinate is ℂ-linear, so the scalar pulled out of the fibre matches multiplication.
    rfl

end HodgeAtoms
