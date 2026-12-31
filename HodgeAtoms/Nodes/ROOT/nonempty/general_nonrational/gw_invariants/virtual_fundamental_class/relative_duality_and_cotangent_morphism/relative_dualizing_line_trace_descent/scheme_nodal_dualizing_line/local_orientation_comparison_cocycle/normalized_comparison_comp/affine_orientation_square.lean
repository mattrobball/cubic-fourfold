module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison_coherence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_cocycle.normalized_comparison_comp.local_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_cocycle.normalized_comparison_comp.affine_orientation_tower
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_cocycle.normalized_comparison_comp.affine_lci_test_refinement

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms

universe u

local notation "Line[" A "]" =>
  localDeterminantLine (LCICurveChart.p A) (LCICurveChart.i A) (LCICurveChart.d A)
    (LCICurveChart.smooth A) (LCICurveChart.positive A)
    (LCICurveChart.regular A) (LCICurveChart.conormalRank A)

/-- Pulling the ratio of the two first affine comparisons to the final affine source
gives the ratio of the two comparisons into the last test chart. -/
@[blueprint "affine_orientation_square"]
theorem affineOrientationSquare
    {S C : Scheme.{u}} {f : C ⟶ S} {A B D : LCICurveChart f}
    {r : B.W ⟶ A.W} {s : D.W ⟶ B.W}
    (hr : r ≫ A.e = B.e) (hs : s ≫ B.e = D.e)
    {x : D.W} (z : NormalizedCompositeLocalData A B D r s x)
    [Algebra.Etale z.K z.L]
    (hKL : Spec.map (CommRingCat.ofHom (algebraMap z.K z.L)) ≫ z.UA.source =
      z.V.source ≫ s ≫ r)
    (hAT' : Spec.map (CommRingCat.ofHom (algebraMap z.K z.L)) ≫ z.UA.source =
      Spec.map (CommRingCat.ofHom (algebraMap z.M z.L)) ≫
        (Spec.map (CommRingCat.ofHom (algebraMap z.K z.M)) ≫ z.UA.source))
    (hIdM : Spec.map (CommRingCat.ofHom (algebraMap z.M z.M)) ≫ z.UB.source =
      z.UB.source) :
    let cAB := affCompTheta z.UA z.TB (z.sB ≫ r)
      (by rw [← Category.assoc, z.hvB, z.hAB]) z.liftAB
    let cBB := affCompTheta z.UB z.TB z.sB (hIdM.trans z.hvB.symm) z.liftBB
    let cBT := affCompTheta z.UB z.T (z.t ≫ s)
      (by rw [← Category.assoc, z.hvT]; exact z.hBD) z.liftBT
    let cAT := affCompTheta z.UA z.T (z.t ≫ (s ≫ r))
      (by rw [← Category.assoc, ← Category.assoc, z.hvT]; exact hKL) z.liftAT
    let back := Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap z.M z.L)))
    let convAT := (Scheme.Modules.pullbackCongr hAT').app Line[A] ≪≫
      ((Scheme.Modules.pullbackComp (Spec.map (CommRingCat.ofHom (algebraMap z.M z.L)))
        (Spec.map (CommRingCat.ofHom (algebraMap z.K z.M)) ≫ z.UA.source)).app Line[A]).symm
    let convB := back.mapIso ((Scheme.Modules.pullbackCongr hIdM).app Line[B]) ≪≫
      (Scheme.Modules.pullbackComp (Spec.map (CommRingCat.ofHom (algebraMap z.M z.L)))
        z.UB.source).app Line[B]
    convAT ≪≫ back.mapIso cAB ≪≫ (back.mapIso cBB).symm ≪≫ convB ≪≫ cBT = cAT := by
  intro cAB cBB cBT cAT back convAT convB
  have cancelChange {X Y Z : Scheme.{u}} (f : X ⟶ Y) {a b : Y ⟶ Z} (p : a = b)
      (h : f ≫ b = f ≫ a) (M : Z.Modules) {N : X.Modules}
      (k : (Scheme.Modules.pullback f).obj ((Scheme.Modules.pullback a).obj M) ≅ N) :
      ((Scheme.Modules.pullback f).mapIso ((Scheme.Modules.pullbackCongr p).app M) ≪≫
        (Scheme.Modules.pullbackComp f b).app M) ≪≫
        ((Scheme.Modules.pullbackCongr h).app M ≪≫
          ((Scheme.Modules.pullbackComp f a).app M).symm) ≪≫ k = k := by
    subst p
    apply Iso.ext
    simp [Scheme.Modules.pullbackCongr]
  have hcurve : Spec.map (CommRingCat.ofHom (algebraMap z.M z.L)) ≫ z.TB.source ≫
      z.DB.e = z.T.source ≫ z.E.e := by
    rw [← z.hsB, ← z.ht, ← Category.assoc z.TB.source, z.hvB, ← Category.assoc,
      z.hBD, Category.assoc, hs, ← Category.assoc, z.hvT]
  obtain ⟨F, W, a, b, ha, hb, hma, hlb, ⟨j⟩, ⟨k⟩⟩ :=
    affineLCITestRefinement z.TB z.T hcurve
  have htb : Spec.map (CommRingCat.ofHom (algebraMap z.L z.L)) ≫ z.T.source =
      W.source ≫ b := by
    rw [Algebra.algebraMap_self]
    change Spec.map (𝟙 (CommRingCat.of z.L)) ≫ z.T.source = W.source ≫ b
    simpa using hlb
  have hIdT : z.T.source =
      Spec.map (CommRingCat.ofHom (algebraMap z.L z.L)) ≫ z.T.source := hlb.trans htb.symm
  let viaM := (Scheme.Modules.pullbackComp
    (Spec.map (CommRingCat.ofHom (algebraMap z.M z.L))) z.TB.source).app Line[z.DB] ≪≫
    affCompTheta z.TB W a hma j
  let viaL := (Scheme.Modules.pullbackCongr hIdT).app Line[z.E] ≪≫
    affCompTheta z.T W b htb k
  -- Each of the two paths to W is the direct comparison. The lifts into W
  -- can differ, as can the maps between chart sources away from Spec L.
  have triangle {Z : LCICurveChart f} {N : Type u} [CommRing N]
      [Algebra z.R N] [Algebra N z.M] [Algebra N z.L]
      [IsScalarTower z.R N z.M] [IsScalarTower z.R N z.L] [IsScalarTower N z.M z.L]
      [Algebra.Etale N z.M] [Algebra.Etale N z.L]
      (U : AffineLCIChartPresentation Z (B := N) z.base)
      (p : z.DB.W ⟶ Z.W) (q : z.E.W ⟶ Z.W)
      (hp : p ≫ Z.e = z.DB.e) (hq : q ≫ Z.e = z.E.e)
      (hm : Spec.map (CommRingCat.ofHom (algebraMap N z.M)) ≫ U.source =
        z.TB.source ≫ p)
      (hl : Spec.map (CommRingCat.ofHom (algebraMap N z.L)) ≫ U.source =
        z.T.source ≫ q)
      (ht : Spec.map (CommRingCat.ofHom (algebraMap N z.L)) ≫ U.source =
        Spec.map (CommRingCat.ofHom (algebraMap z.M z.L)) ≫
          (Spec.map (CommRingCat.ofHom (algebraMap N z.M)) ≫ U.source))
      (g : U.extension.Hom z.TB.extension) (i : U.extension.Hom z.T.extension) :
      affCompTheta U z.T q hl i ≪≫ viaL =
        ((Scheme.Modules.pullbackCongr ht).app Line[Z] ≪≫
          ((Scheme.Modules.pullbackComp (Spec.map (CommRingCat.ofHom (algebraMap z.M z.L)))
            (Spec.map (CommRingCat.ofHom (algebraMap N z.M)) ≫ U.source)).app Line[Z]).symm) ≪≫
        back.mapIso (affCompTheta U z.TB p hm g) ≪≫ viaM := by
    have hmp : Spec.map (CommRingCat.ofHom (algebraMap N z.L)) ≫ U.source =
        W.source ≫ a ≫ p := by rw [ht, hm, ← Category.assoc, hma, Category.assoc]
    have hlq : Spec.map (CommRingCat.ofHom (algebraMap N z.L)) ≫ U.source =
        W.source ≫ b ≫ q := by rw [hl, hlb, Category.assoc]
    exact (affCompTheta_comp U z.T W q b hl htb hlq hq hb i k).symm.trans
      ((affCompTheta_irrel_r' U W _ _ hlq hmp (k.comp i)).trans
        ((affCompTheta_lift_indep U W _ hmp (k.comp i) (j.comp g)).trans
          (affCompTheta_tower U z.TB W p a hp ha hm hma hmp ht g j)))
  have hA : cAT ≪≫ viaL = convAT ≪≫ back.mapIso cAB ≪≫ viaM := by
    exact triangle z.UA (z.sB ≫ r) (z.t ≫ s ≫ r)
      (by rw [Category.assoc, hr, z.hsB])
      (by rw [Category.assoc, Category.assoc, hr, hs, z.ht])
      (by rw [← Category.assoc, z.hvB, z.hAB])
      (by rw [← Category.assoc, ← Category.assoc, z.hvT]; exact hKL)
      hAT' z.liftAB z.liftAT
  have hB : convB ≪≫ cBT ≪≫ viaL = back.mapIso cBB ≪≫ viaM := by
    have ht : Spec.map (CommRingCat.ofHom (algebraMap z.M z.L)) ≫ z.UB.source =
        Spec.map (CommRingCat.ofHom (algebraMap z.M z.L)) ≫
          (Spec.map (CommRingCat.ofHom (algebraMap z.M z.M)) ≫ z.UB.source) := by rw [hIdM]
    have h : cBT ≪≫ viaL =
        ((Scheme.Modules.pullbackCongr ht).app Line[B] ≪≫
          ((Scheme.Modules.pullbackComp (Spec.map (CommRingCat.ofHom (algebraMap z.M z.L)))
            (Spec.map (CommRingCat.ofHom (algebraMap z.M z.M)) ≫ z.UB.source)).app Line[B]).symm) ≪≫
        back.mapIso cBB ≪≫ viaM :=
      triangle z.UB z.sB (z.t ≫ s) z.hsB
        (by rw [Category.assoc, hs, z.ht]) (hIdM.trans z.hvB.symm)
        (by rw [← Category.assoc, z.hvT]; exact z.hBD) ht z.liftBB z.liftBT
    rw [h]
    exact cancelChange _ hIdM ht Line[B] _
  clear_value viaM viaL cAT cAB cBT cBB convAT convB
  apply Iso.ext
  apply (cancel_mono viaL.hom).mp
  have hA' := congrArg Iso.hom hA
  have hB' := congrArg Iso.hom hB
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc] at hA' hB' ⊢
  rw [hA', hB', Iso.inv_hom_id_assoc]

end HodgeAtoms
