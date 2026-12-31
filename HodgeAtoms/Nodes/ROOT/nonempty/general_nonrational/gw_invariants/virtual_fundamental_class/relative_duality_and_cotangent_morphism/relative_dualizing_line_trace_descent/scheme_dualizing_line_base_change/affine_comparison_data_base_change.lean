module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.chart_comparison_gluing.affine_local_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_dualizing_line_base_change.chart_base_change
import TauCeti.AlgebraicGeometry.Pullback.SpecMap
import StacksFrontier.RingTheory.FinitePresentation.ColimitsII.TensorProductStage
import StacksFrontier.AlgebraicGeometry.FibreProductAffineChart.Basic

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace HodgeAtoms

/-- Base change of compatible affine chart-comparison data `z` around `kE x`
along a Cartesian square of flat families, producing compatible affine
presentations over an affine open `Spec R' ⟶ S'` covering `x` with commuting
extension lifts. -/
@[blueprint "affine_comparison_data_base_change"]
theorem chartComparisonAffineLocalData_baseChange
    {S C S' C' : Scheme.{u}} {f : C ⟶ S} [Flat f] {f' : C' ⟶ S'} {g : S' ⟶ S} {gC : C' ⟶ C}
    (hsq : IsPullback gC f' f g)
    (A E : LCICurveChart f) (A' E' : LCICurveChart f')
    (kA : A'.W ⟶ A.W) (lA : A'.P ⟶ A.P) (hdA : A.d = A'.d)
    (heA : IsPullback kA A'.e A.e gC) (hlA : IsPullback lA A'.p A.p g)
    (hiA : IsPullback kA A'.i A.i lA)
    (kE : E'.W ⟶ E.W) (lE : E'.P ⟶ E.P) (hdE : E.d = E'.d)
    (heE : IsPullback kE E'.e E.e gC) (hlE : IsPullback lE E'.p E.p g)
    (hiE : IsPullback kE E'.i E.i lE)
    (r : E.W ⟶ A.W) (r' : E'.W ⟶ A'.W) [Etale r] [Etale r']
    (hr : r ≫ A.e = E.e) (hr' : r' ≫ A'.e = E'.e) (hk : r' ≫ kA = kE ≫ r)
    (x : E'.W) (z : ChartComparisonAffineLocalData A E r hr (kE x)) :
    letI := z.commRingR
    letI := z.commRingK
    letI := z.commRingL
    letI := z.algebraRK
    letI := z.algebraRL
    letI := z.algebraKL
    letI := z.scalarTower
    letI := z.etaleKL
    letI := z.baseOpen
    letI := z.etaleS
    ∃ (R' K' L' : Type u) (_ : CommRing R') (_ : CommRing K') (_ : CommRing L')
      (_ : Algebra R' K') (_ : Algebra R' L') (_ : Algebra K' L')
      (_ : IsScalarTower R' K' L') (_ : Algebra.Etale K' L')
      (_ : Algebra z.R R') (_ : Algebra z.K K') (_ : Algebra z.L L')
      (_ : Algebra z.R K') (_ : Algebra z.R L') (_ : Algebra z.K L')
      (_ : IsScalarTower z.R R' K') (_ : IsScalarTower z.R z.K K')
      (_ : IsScalarTower z.R R' L') (_ : IsScalarTower z.R z.L L')
      (_ : IsScalarTower z.K z.L L') (_ : IsScalarTower z.K K' L')
      (aS' : Spec (CommRingCat.of R') ⟶ S') (_ : IsOpenImmersion aS')
      (D' : LCICurveChart f') (kD : D'.W ⟶ z.D.W) (lD : D'.P ⟶ z.D.P)
      (s' : D'.W ⟶ E'.W) (_ : Etale s')
      (U' : AffineLCIChartPresentation A' (B := K') aS')
      (V' : AffineLCIChartPresentation E' (B := L') aS')
      (T' : AffineLCIChartPresentation D' (B := L') aS')
      (φU : z.U.extension.Hom U'.extension)
      (φV : z.V.extension.Hom V'.extension)
      (φT : z.T.extension.Hom T'.extension)
      (liftU' : U'.extension.Hom T'.extension)
      (liftV' : V'.extension.Hom T'.extension),
      z.D.d = D'.d ∧
      IsPullback kD D'.e z.D.e gC ∧
      IsPullback lD D'.p z.D.p g ∧
      IsPullback kD D'.i z.D.i lD ∧
      s' ≫ E'.e = D'.e ∧
      s' ≫ kE = kD ≫ z.s ∧
      aS' ≫ g = Spec.map (CommRingCat.ofHom (algebraMap z.R R')) ≫ z.base ∧
      U'.ambient ≫ lA = Spec.map (CommRingCat.ofHom φU.toRingHom) ≫ z.U.ambient ∧
      U'.source ≫ kA = Spec.map (CommRingCat.ofHom (algebraMap z.K K')) ≫ z.U.source ∧
      V'.ambient ≫ lE = Spec.map (CommRingCat.ofHom φV.toRingHom) ≫ z.V.ambient ∧
      V'.source ≫ kE = Spec.map (CommRingCat.ofHom (algebraMap z.L L')) ≫ z.V.source ∧
      T'.ambient ≫ lD = Spec.map (CommRingCat.ofHom φT.toRingHom) ≫ z.T.ambient ∧
      T'.source ≫ kD = Spec.map (CommRingCat.ofHom (algebraMap z.L L')) ≫ z.T.source ∧
      T'.source ≫ s' = V'.source ∧
      Spec.map (CommRingCat.ofHom (algebraMap K' L')) ≫ U'.source = V'.source ≫ r' ∧
      liftU'.comp φU = φT.comp z.liftU ∧
      liftV'.comp φV = φT.comp z.liftV ∧
      (letI : IsOpenImmersion V'.source := V'.sourceOpen; x ∈ V'.source.opensRange) := by
  classical
  letI := z.etaleS
  obtain ⟨D', kD, lD, hdD, heD, hlD, hiD⟩ :=
    lciCurveChart_exists_baseChange hsq z.D
  have hw : (kD ≫ z.s) ≫ E.e = D'.e ≫ gC := by
    rw [Category.assoc, z.hs, heD.w]
  let s' : D'.W ⟶ E'.W := heE.lift (kD ≫ z.s) D'.e hw
  have hs'e : s' ≫ E'.e = D'.e := heE.lift_snd _ _ _
  have hs'k : s' ≫ kE = kD ≫ z.s := heE.lift_fst _ _ _
  have hs'pb : IsPullback kD s' z.s kE := by
    apply IsPullback.of_bot (v₂₁ := E'.e) (v₂₂ := E.e) _ hs'k.symm heE
    simpa only [hs'e, z.hs] using heD
  have hs'etale : Etale s' :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback hs'pb z.etaleS
  letI := z.commRingR
  letI := z.commRingL
  letI := z.algebraRL
  letI := z.baseOpen
  letI := z.V_sourceOpen
  have hVbase : z.V.source ≫ E.e ≫ f =
      Spec.map (CommRingCat.ofHom (algebraMap z.V.extension.Ring z.L)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap z.R z.V.extension.Ring)) ≫ z.base := by
    calc
      z.V.source ≫ E.e ≫ f = z.V.source ≫ E.i ≫ E.p := by rw [E.comm]
      _ = Spec.map (CommRingCat.ofHom (algebraMap z.V.extension.Ring z.L)) ≫
          z.V.ambient ≫ E.p := by rw [← Category.assoc, z.V.cartesian.w, Category.assoc]
      _ = Spec.map (CommRingCat.ofHom (algebraMap z.V.extension.Ring z.L)) ≫
          Spec.map (CommRingCat.ofHom (algebraMap z.R z.V.extension.Ring)) ≫ z.base := by
            rw [z.V.overBase]
  have hxbase : g (f' (E'.e x)) ∈ z.base.opensRange := by
    obtain ⟨y, hy⟩ := Scheme.Hom.mem_opensRange.mp z.point_mem_source
    apply Scheme.Hom.mem_opensRange.mpr
    refine ⟨(Spec.map (CommRingCat.ofHom (algebraMap z.R z.V.extension.Ring)))
      ((Spec.map (CommRingCat.ofHom (algebraMap z.V.extension.Ring z.L))) y), ?_⟩
    have h₁ := congrArg (fun m => m x) heE.w
    have h₂ := congrArg (fun m => m (E'.e x)) hsq.w
    have h₃ := congrArg (fun m => m y) hVbase
    simp only [Scheme.Hom.comp_apply] at h₁ h₂ h₃
    rw [hy] at h₃
    exact h₃.symm.trans (h₁ ▸ h₂)
  obtain ⟨R', aS', haS', hxS', hS'sub⟩ :=
    Scheme.exists_affine_mem_range_and_range_subset (X := S')
      (x := f' (E'.e x)) (U := g ⁻¹ᵁ z.base.opensRange) hxbase
  letI : IsOpenImmersion aS' := haS'
  have hrange : Set.range (aS' ≫ g) ⊆ Set.range z.base := by
    rintro _ ⟨y, rfl⟩
    exact hS'sub ⟨y, rfl⟩
  let aR : Spec R' ⟶ Spec (CommRingCat.of z.R) :=
    IsOpenImmersion.lift z.base (aS' ≫ g) hrange
  letI : Algebra z.R R' := (Spec.preimage aR).hom.toAlgebra
  have haS'base : aS' ≫ g =
      Spec.map (CommRingCat.ofHom (algebraMap z.R R')) ≫ z.base := by
    change aS' ≫ g = Spec.map (Spec.preimage aR) ≫ z.base
    rw [Spec.map_preimage]
    exact (IsOpenImmersion.lift_fac z.base (aS' ≫ g) hrange).symm
  letI := z.commRingK
  letI := z.algebraRK
  have hsource : ∀ (Q : LCICurveChart f) (B : Type u) [CommRing B] [Algebra z.R B]
      (P : AffineLCIChartPresentation Q (B := B) z.base),
      P.source ≫ (Q.e ≫ f) = Spec.map (CommRingCat.ofHom (algebraMap z.R B)) ≫ z.base := by
    intro Q B _ _ P
    calc
      P.source ≫ (Q.e ≫ f) = (P.source ≫ Q.i) ≫ Q.p := by
        simp only [Category.assoc, Q.comm]
      _ = Spec.map (CommRingCat.ofHom (algebraMap P.extension.Ring B)) ≫
          Spec.map (CommRingCat.ofHom (algebraMap z.R P.extension.Ring)) ≫ z.base := by
            rw [P.cartesian.w, Category.assoc, P.overBase]
      _ = Spec.map (CommRingCat.ofHom (algebraMap z.R B)) ≫ z.base := by
            have hm : CommRingCat.ofHom (algebraMap z.R B) =
                CommRingCat.ofHom (algebraMap z.R P.extension.Ring) ≫
                  CommRingCat.ofHom (algebraMap P.extension.Ring B) := by
              rw [← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]
            rw [hm, Spec.map_comp, Category.assoc]
  have hAE : IsPullback kA (A'.e ≫ f') (A.e ≫ f) g := heA.paste_vert hsq
  have hEE : IsPullback kE (E'.e ≫ f') (E.e ≫ f) g := heE.paste_vert hsq
  have hDE : IsPullback kD (D'.e ≫ f') (z.D.e ≫ f) g := heD.paste_vert hsq
  let aU := TauCeti.AlgebraicGeometry.tensorProductChart hAE.flip haS'base.symm
    (hsource A z.K z.U).symm
  let aV := TauCeti.AlgebraicGeometry.tensorProductChart hEE.flip haS'base.symm
    (hsource E z.L z.V).symm
  let aT := TauCeti.AlgebraicGeometry.tensorProductChart hDE.flip haS'base.symm
    (hsource z.D z.L z.T).symm
  have haUopen : IsOpenImmersion aU := by
    letI := z.U.sourceOpen
    infer_instance
  have haVopen : IsOpenImmersion aV := by infer_instance
  have haTopen : IsOpenImmersion aT := by
    letI := z.T.sourceOpen
    infer_instance
  have hxV : x ∈ (letI : IsOpenImmersion aV := haVopen; aV.opensRange) := by
    letI : IsOpenImmersion aV := haVopen
    apply Scheme.Hom.mem_opensRange.mpr
    let y := hEE.flip.isoPullback.hom x
    have hy₁ : (pullback.fst g (E.e ≫ f)) y ∈ aS'.opensRange := by
      apply Scheme.Hom.mem_opensRange.mpr
      have hy₁eq : (pullback.fst g (E.e ≫ f)) y = f' (E'.e x) := by
        change (hEE.flip.isoPullback.hom ≫ pullback.fst _ _) x = _
        rw [IsPullback.isoPullback_hom_fst, Scheme.Hom.comp_apply]
      rw [hy₁eq]
      exact hxS'
    have hy₂ : (pullback.snd g (E.e ≫ f)) y ∈ z.V.source.opensRange := by
      simpa only [y, ← Scheme.Hom.comp_apply, IsPullback.isoPullback_hom_snd] using
        z.point_mem_source
    obtain ⟨q, hq⟩ := Stacks.FibreProductAffineChart.mem_range_pullbackMap
      haS'base.symm (hsource E z.L z.V).symm y hy₁ hy₂
    refine ⟨(pullbackSpecIso z.R R' z.L).hom q, ?_⟩
    have hc : (pullbackSpecIso z.R R' z.L).hom ≫ aV =
        pullback.map _ _ _ _ aS' z.V.source z.base haS'base.symm
          (hsource E z.L z.V).symm ≫ hEE.flip.isoPullback.inv := by
      apply hEE.flip.hom_ext
      · simp [aV, Category.assoc]
      · simp [aV, Category.assoc]
    rw [← Scheme.Hom.comp_apply, hc, Scheme.Hom.comp_apply, hq]
    change hEE.flip.isoPullback.inv (hEE.flip.isoPullback.hom x) = x
    exact Scheme.hom_inv_apply hEE.flip.isoPullback x
  let bU := TauCeti.AlgebraicGeometry.tensorProductChart hlA.flip haS'base.symm
    z.U.overBase.symm
  let bV := TauCeti.AlgebraicGeometry.tensorProductChart hlE.flip haS'base.symm
    z.V.overBase.symm
  let bT := TauCeti.AlgebraicGeometry.tensorProductChart hlD.flip haS'base.symm
    z.T.overBase.symm
  have hbUopen : IsOpenImmersion bU := by
    letI := z.U.ambientOpen
    infer_instance
  have hbVopen : IsOpenImmersion bV := by
    letI := z.V.ambientOpen
    infer_instance
  have hbTopen : IsOpenImmersion bT := by
    letI := z.T.ambientOpen
    infer_instance
  let PU := z.U.extension.baseChange (T := R')
  let PV := z.V.extension.baseChange (T := R')
  let PT := z.T.extension.baseChange (T := R')
  have hPU : Algebra.Smooth R' PU.Ring := by
    letI := z.U.smooth
    change Algebra.Smooth R' (TensorProduct z.R R' z.U.extension.Ring)
    infer_instance
  have hPV : Algebra.Smooth R' PV.Ring := by
    letI := z.V.smooth
    change Algebra.Smooth R' (TensorProduct z.R R' z.V.extension.Ring)
    infer_instance
  have hPT : Algebra.Smooth R' PT.Ring := by
    letI := z.T.smooth
    change Algebra.Smooth R' (TensorProduct z.R R' z.T.extension.Ring)
    infer_instance
  letI : Algebra z.K (TensorProduct z.R R' z.K) := Algebra.TensorProduct.rightAlgebra
  letI : Algebra z.L (TensorProduct z.R R' z.L) := Algebra.TensorProduct.rightAlgebra
  let φU : z.U.extension.Hom PU := Algebra.Extension.toBaseChange R'
  let φV : z.V.extension.Hom PV := Algebra.Extension.toBaseChange R'
  let φT : z.T.extension.Hom PT := Algebra.Extension.toBaseChange R'
  letI := z.algebraKL
  letI := z.scalarTower
  letI := z.etaleKL
  let K' := TensorProduct z.R R' z.K
  let L' := TensorProduct z.R R' z.L
  let KLmap : K' →ₐ[R'] L' := Algebra.TensorProduct.map (AlgHom.id R' R')
    (IsScalarTower.toAlgHom z.R z.K z.L)
  letI : Algebra K' L' := KLmap.toRingHom.toAlgebra
  letI : Algebra z.K L' :=
    ((algebraMap z.L L').comp (algebraMap z.K z.L)).toAlgebra
  letI : IsScalarTower z.K z.L L' := .of_algebraMap_eq (by intro x; rfl)
  letI : IsScalarTower z.K K' L' := .of_algebraMap_eq (by
    intro x
    rfl)
  letI : IsScalarTower R' K' L' := .of_algebraMap_eq (by
    intro x
    change (algebraMap R' L') x = KLmap ((algebraMap R' K') x)
    simp [K', L', KLmap, Algebra.TensorProduct.algebraMap_apply])
  letI : Algebra.IsPushout z.K z.L K' L' :=
    Stacks.Algebra.IsPushout.tensorProduct_map_id (R := z.R) (A := R') (B := z.K)
      (C := z.L) (by intro x; rfl)
  letI : Algebra.IsPushout z.K K' z.L L' := Algebra.IsPushout.symm inferInstance
  have hKL : Algebra.Etale K' L' :=
    Algebra.Etale.of_equiv (Algebra.IsPushout.equiv z.K K' z.L L')
  let liftUmap := Algebra.TensorProduct.map (AlgHom.id R' R') z.liftU.toAlgHom
  let liftVmap := Algebra.TensorProduct.map (AlgHom.id R' R') z.liftV.toAlgHom
  let liftU' : PU.Hom PT :=
    { toRingHom := liftUmap.toRingHom
      toRingHom_algebraMap := by
        intro x
        change liftUmap (algebraMap R' _ x) = algebraMap R' _ x
        exact liftUmap.commutes x
      algebraMap_toRingHom := by
        intro a
        change (Algebra.TensorProduct.map (AlgHom.id R' R')
          (IsScalarTower.toAlgHom z.R z.T.extension.Ring z.L)) (liftUmap a) =
            KLmap ((Algebra.TensorProduct.map (AlgHom.id R' R')
              (IsScalarTower.toAlgHom z.R z.U.extension.Ring z.K)) a)
        induction a using TensorProduct.induction_on with
        | zero => simp
        | add a b ha hb => simp [ha, hb]
        | tmul a b =>
          simp [liftUmap, KLmap, z.liftU.algebraMap_toRingHom]
          rfl }
  let liftV' : PV.Hom PT :=
    { toRingHom := liftVmap.toRingHom
      toRingHom_algebraMap := by
        intro x
        change liftVmap (algebraMap R' _ x) = algebraMap R' _ x
        exact liftVmap.commutes x
      algebraMap_toRingHom := by
        intro a
        change (Algebra.TensorProduct.map (AlgHom.id R' R')
          (IsScalarTower.toAlgHom z.R z.T.extension.Ring z.L)) (liftVmap a) =
            (Algebra.TensorProduct.map (AlgHom.id R' R')
              (IsScalarTower.toAlgHom z.R z.V.extension.Ring z.L)) a
        induction a using TensorProduct.induction_on with
        | zero => simp
        | add a b ha hb => simp [ha, hb]
        | tmul a b =>
          simp [liftVmap, z.liftV.algebraMap_toRingHom] }
  have hliftU : liftU'.comp φU = φT.comp z.liftU := by
    apply Algebra.Extension.Hom.ext
    ext t
    change liftUmap (TensorProduct.tmul z.R 1 t) =
      TensorProduct.tmul z.R 1 (z.liftU.toRingHom t)
    simp [liftUmap]
  have hliftV : liftV'.comp φV = φT.comp z.liftV := by
    apply Algebra.Extension.Hom.ext
    ext t
    change liftVmap (TensorProduct.tmul z.R 1 t) =
      TensorProduct.tmul z.R 1 (z.liftV.toRingHom t)
    simp [liftVmap]
  have hspec : ∀ (B : Type u) [CommRing B] [Algebra z.R B] (P : Algebra.Extension z.R B),
      letI : Algebra B (TensorProduct z.R R' B) := Algebra.TensorProduct.rightAlgebra
      IsPullback
        (Spec.map (CommRingCat.ofHom (algebraMap B (TensorProduct z.R R' B))))
        (Spec.map (CommRingCat.ofHom (algebraMap (P.baseChange (T := R')).Ring
          (TensorProduct z.R R' B))))
        (Spec.map (CommRingCat.ofHom (algebraMap P.Ring B)))
        (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight
          (R := z.R) (A := R') (B := P.Ring)).toRingHom)) := by
    intro B _ _ P
    letI : Algebra B (TensorProduct z.R R' B) := Algebra.TensorProduct.rightAlgebra
    letI : Algebra P.Ring (TensorProduct z.R R' P.Ring) := Algebra.TensorProduct.rightAlgebra
    letI : Algebra P.Ring (TensorProduct z.R R' B) :=
      ((algebraMap B (TensorProduct z.R R' B)).comp (algebraMap P.Ring B)).toAlgebra
    letI : Algebra (TensorProduct z.R R' P.Ring) (TensorProduct z.R R' B) :=
      (P.baseChange (T := R')).algebra₂
    letI : IsScalarTower P.Ring B (TensorProduct z.R R' B) :=
      .of_algebraMap_eq (by intro x; rfl)
    letI : IsScalarTower P.Ring (TensorProduct z.R R' P.Ring) (TensorProduct z.R R' B) :=
      .of_algebraMap_eq (by intro x; rfl)
    letI : Algebra.IsPushout P.Ring B (TensorProduct z.R R' P.Ring) (TensorProduct z.R R' B) :=
      Stacks.Algebra.IsPushout.tensorProduct_map_id (R := z.R) (A := R') (B := P.Ring)
        (C := B) (by intro x; rfl)
    exact AlgebraicGeometry.isPullback_SpecMap_of_isPushout _ _ _ _
      (CommRingCat.isPushout_of_isPushout P.Ring B (TensorProduct z.R R' P.Ring)
        (TensorProduct z.R R' B))
  have hcart : ∀ (Q : LCICurveChart f) (Q' : LCICurveChart f')
      (k : Q'.W ⟶ Q.W) (l : Q'.P ⟶ Q.P)
      (he : IsPullback k Q'.e Q.e gC) (hl : IsPullback l Q'.p Q.p g)
      (hi : IsPullback k Q'.i Q.i l) (B : Type u) [CommRing B] [Algebra z.R B]
      (P : AffineLCIChartPresentation Q (B := B) z.base),
      let hW := (he.paste_vert hsq).flip
      let source := TauCeti.AlgebraicGeometry.tensorProductChart hW haS'base.symm
        (hsource Q B P).symm
      let ambient := TauCeti.AlgebraicGeometry.tensorProductChart hl.flip haS'base.symm
        P.overBase.symm
      IsPullback source
        (Spec.map (CommRingCat.ofHom (algebraMap (P.extension.baseChange (T := R')).Ring
          (TensorProduct z.R R' B)))) Q'.i ambient := by
    intro Q Q' k l he hl hi B _ _ P
    letI : Algebra B (TensorProduct z.R R' B) := Algebra.TensorProduct.rightAlgebra
    let hw := (he.paste_vert hsq).flip
    let source := TauCeti.AlgebraicGeometry.tensorProductChart hw haS'base.symm
      (hsource Q B P).symm
    let ambient := TauCeti.AlgebraicGeometry.tensorProductChart hl.flip haS'base.symm
      P.overBase.symm
    have hs : source ≫ k = Spec.map (CommRingCat.ofHom
        (algebraMap B (TensorProduct z.R R' B))) ≫ P.source := by
      dsimp only [source]
      rw [TauCeti.AlgebraicGeometry.tensorProductChart_snd]
    have ha : ambient ≫ l = Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight (R := z.R) (A := R') (B := P.extension.Ring)).toRingHom) ≫
        P.ambient := by
      dsimp only [ambient]
      rw [TauCeti.AlgebraicGeometry.tensorProductChart_snd]
    have hc : source ≫ Q'.i = Spec.map (CommRingCat.ofHom
        (algebraMap (P.extension.baseChange (T := R')).Ring (TensorProduct z.R R' B))) ≫ ambient := by
      apply hl.hom_ext
      · calc
          (source ≫ Q'.i) ≫ l = (source ≫ k) ≫ Q.i := by
            simp only [Category.assoc, ← hi.w]
          _ = (Spec.map (CommRingCat.ofHom (algebraMap B (TensorProduct z.R R' B))) ≫
              P.source) ≫ Q.i := by rw [hs]
          _ = (Spec.map (CommRingCat.ofHom (algebraMap B (TensorProduct z.R R' B))) ≫
              Spec.map (CommRingCat.ofHom (algebraMap P.extension.Ring B))) ≫ P.ambient := by
                rw [Category.assoc, P.cartesian.w, ← Category.assoc]
          _ = (Spec.map (CommRingCat.ofHom (algebraMap (P.extension.baseChange (T := R')).Ring
                (TensorProduct z.R R' B))) ≫
              Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight
                (R := z.R) (A := R') (B := P.extension.Ring)).toRingHom)) ≫ P.ambient := by
                rw [(hspec B P.extension).w]
          _ = (Spec.map (CommRingCat.ofHom (algebraMap (P.extension.baseChange (T := R')).Ring
                (TensorProduct z.R R' B))) ≫ ambient) ≫ l := by
                have h := congrArg (fun m => Spec.map (CommRingCat.ofHom
                  (algebraMap (P.extension.baseChange (T := R')).Ring
                    (TensorProduct z.R R' B))) ≫ m) ha.symm
                exact (Category.assoc _ _ _).trans (h.trans (Category.assoc _ _ _).symm)
      · have hsbase : source ≫ (Q'.e ≫ f') = Spec.map (CommRingCat.ofHom
            (algebraMap R' (TensorProduct z.R R' B))) ≫ aS' := by
          dsimp only [source]
          rw [TauCeti.AlgebraicGeometry.tensorProductChart_fst]
        have habase : ambient ≫ Q'.p = Spec.map (CommRingCat.ofHom
            (algebraMap R' (P.extension.baseChange (T := R')).Ring)) ≫ aS' := by
          change ambient ≫ Q'.p = Spec.map (CommRingCat.ofHom
            (algebraMap R' (TensorProduct z.R R' P.extension.Ring))) ≫ aS'
          dsimp only [ambient]
          rw [TauCeti.AlgebraicGeometry.tensorProductChart_fst]
        have hring : CommRingCat.ofHom (algebraMap R' (TensorProduct z.R R' B)) =
            CommRingCat.ofHom (algebraMap R' (P.extension.baseChange (T := R')).Ring) ≫
              CommRingCat.ofHom (algebraMap (P.extension.baseChange (T := R')).Ring
                (TensorProduct z.R R' B)) := by
          rw [← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]
        calc
          (source ≫ Q'.i) ≫ Q'.p = source ≫ (Q'.e ≫ f') := by
            simp only [Category.assoc, Q'.comm]
          _ = Spec.map (CommRingCat.ofHom (algebraMap R' (TensorProduct z.R R' B))) ≫ aS' := hsbase
          _ = (Spec.map (CommRingCat.ofHom (algebraMap (P.extension.baseChange (T := R')).Ring
                (TensorProduct z.R R' B))) ≫ ambient) ≫ Q'.p := by
            rw [hring, Spec.map_comp, Category.assoc, ← habase]
            exact (Category.assoc _ _ _).symm
    apply (IsPullback.paste_horiz_iff hi hc).mp
    rw [hs]
    have hout := (hspec B P.extension).paste_horiz P.cartesian
    exact ha.symm ▸ hout
  let U' : AffineLCIChartPresentation A' (B := K') aS' :=
    { extension := PU, smooth := hPU, ambient := bU, ambientOpen := hbUopen,
      source := aU, sourceOpen := haUopen, overBase := by
        change bU ≫ A'.p = Spec.map (CommRingCat.ofHom
          (algebraMap R' (TensorProduct z.R R' z.U.extension.Ring))) ≫ aS'
        rw [TauCeti.AlgebraicGeometry.tensorProductChart_fst]
      cartesian := hcart A A' kA lA heA hlA hiA z.K z.U }
  let V' : AffineLCIChartPresentation E' (B := L') aS' :=
    { extension := PV, smooth := hPV, ambient := bV, ambientOpen := hbVopen,
      source := aV, sourceOpen := haVopen, overBase := by
        change bV ≫ E'.p = Spec.map (CommRingCat.ofHom
          (algebraMap R' (TensorProduct z.R R' z.V.extension.Ring))) ≫ aS'
        rw [TauCeti.AlgebraicGeometry.tensorProductChart_fst]
      cartesian := hcart E E' kE lE heE hlE hiE z.L z.V }
  let T' : AffineLCIChartPresentation D' (B := L') aS' :=
    { extension := PT, smooth := hPT, ambient := bT, ambientOpen := hbTopen,
      source := aT, sourceOpen := haTopen, overBase := by
        change bT ≫ D'.p = Spec.map (CommRingCat.ofHom
          (algebraMap R' (TensorProduct z.R R' z.T.extension.Ring))) ≫ aS'
        rw [TauCeti.AlgebraicGeometry.tensorProductChart_fst]
      cartesian := hcart z.D D' kD lD heD hlD hiD z.L z.T }
  refine ⟨R', K', L', inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, hKL,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    aS', haS', D', kD, lD, s', hs'etale, U', V', T', φU, φV, φT, liftU', liftV',
    hdD, heD, hlD, hiD, hs'e, hs'k, haS'base, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    hliftU, hliftV, ?_⟩
  · change bU ≫ lA = _
    dsimp only [bU, φU, Algebra.Extension.toBaseChange_toRingHom]
    rw [TauCeti.AlgebraicGeometry.tensorProductChart_snd]
    rw [Algebra.Extension.toBaseChange_toRingHom]
    rfl
  · change aU ≫ kA = _
    dsimp only [aU]
    rw [TauCeti.AlgebraicGeometry.tensorProductChart_snd]
  · change bV ≫ lE = _
    dsimp only [bV, φV, Algebra.Extension.toBaseChange_toRingHom]
    rw [TauCeti.AlgebraicGeometry.tensorProductChart_snd]
    rw [Algebra.Extension.toBaseChange_toRingHom]
    rfl
  · change aV ≫ kE = _
    dsimp only [aV]
    rw [TauCeti.AlgebraicGeometry.tensorProductChart_snd]
  · change bT ≫ lD = _
    dsimp only [bT, φT, Algebra.Extension.toBaseChange_toRingHom]
    rw [TauCeti.AlgebraicGeometry.tensorProductChart_snd]
    rw [Algebra.Extension.toBaseChange_toRingHom]
    rfl
  · change aT ≫ kD = _
    dsimp only [aT]
    rw [TauCeti.AlgebraicGeometry.tensorProductChart_snd]
  · change aT ≫ s' = aV
    have hT : aT ≫ kD = Spec.map (CommRingCat.ofHom (algebraMap z.L L')) ≫ z.T.source := by
      dsimp only [aT]
      rw [TauCeti.AlgebraicGeometry.tensorProductChart_snd]
    have hV : aV ≫ kE = Spec.map (CommRingCat.ofHom (algebraMap z.L L')) ≫ z.V.source := by
      dsimp only [aV]
      rw [TauCeti.AlgebraicGeometry.tensorProductChart_snd]
    apply heE.hom_ext
    · calc
        (aT ≫ s') ≫ kE = (aT ≫ kD) ≫ z.s := by simp only [Category.assoc, hs'k]
        _ = (Spec.map (CommRingCat.ofHom (algebraMap z.L L')) ≫ z.T.source) ≫ z.s := by rw [hT]
        _ = aV ≫ kE := by rw [Category.assoc, z.hv, ← hV]
    · rw [Category.assoc, hs'e]
      apply hsq.hom_ext
      · calc
          (aT ≫ D'.e) ≫ gC = (aT ≫ kD) ≫ z.D.e := by simp only [Category.assoc, ← heD.w]
          _ = (Spec.map (CommRingCat.ofHom (algebraMap z.L L')) ≫ z.T.source) ≫ z.D.e := by rw [hT]
          _ = (Spec.map (CommRingCat.ofHom (algebraMap z.L L')) ≫ z.V.source) ≫ E.e := by
            rw [← z.hs, ← Category.assoc, Category.assoc (Spec.map _) z.T.source z.s, z.hv]
          _ = (aV ≫ E'.e) ≫ gC := by rw [← hV]; simp only [Category.assoc, heE.w]
      · have hTbase : aT ≫ (D'.e ≫ f') =
            Spec.map (CommRingCat.ofHom (algebraMap R' L')) ≫ aS' := by
          dsimp only [aT]
          rw [TauCeti.AlgebraicGeometry.tensorProductChart_fst]
        have hVbase' : aV ≫ (E'.e ≫ f') =
            Spec.map (CommRingCat.ofHom (algebraMap R' L')) ≫ aS' := by
          dsimp only [aV]
          rw [TauCeti.AlgebraicGeometry.tensorProductChart_fst]
        simpa only [Category.assoc, hTbase, hVbase']
  · change Spec.map (CommRingCat.ofHom (algebraMap K' L')) ≫ aU = aV ≫ r'
    have hU : aU ≫ kA = Spec.map (CommRingCat.ofHom (algebraMap z.K K')) ≫ z.U.source := by
      dsimp only [aU]
      rw [TauCeti.AlgebraicGeometry.tensorProductChart_snd]
    have hV : aV ≫ kE = Spec.map (CommRingCat.ofHom (algebraMap z.L L')) ≫ z.V.source := by
      dsimp only [aV]
      rw [TauCeti.AlgebraicGeometry.tensorProductChart_snd]
    have hrings : (algebraMap K' L').comp (algebraMap z.K K') =
        (algebraMap z.L L').comp (algebraMap z.K z.L) :=
      (IsScalarTower.algebraMap_eq z.K K' L').symm.trans
        (IsScalarTower.algebraMap_eq z.K z.L L')
    have hmap : Spec.map (CommRingCat.ofHom (algebraMap K' L')) ≫
          Spec.map (CommRingCat.ofHom (algebraMap z.K K')) =
        Spec.map (CommRingCat.ofHom (algebraMap z.L L')) ≫
          Spec.map (CommRingCat.ofHom (algebraMap z.K z.L)) := by
      simp only [← Spec.map_comp, ← CommRingCat.ofHom_comp]
      rw [hrings]
    have hf : (Spec.map (CommRingCat.ofHom (algebraMap K' L')) ≫ aU) ≫ kA =
        (aV ≫ r') ≫ kA := by
      calc
        (Spec.map (CommRingCat.ofHom (algebraMap K' L')) ≫ aU) ≫ kA =
            Spec.map (CommRingCat.ofHom (algebraMap K' L')) ≫
              (Spec.map (CommRingCat.ofHom (algebraMap z.K K')) ≫ z.U.source) := by
                rw [Category.assoc, hU]
        _ = Spec.map (CommRingCat.ofHom (algebraMap z.L L')) ≫ (z.V.source ≫ r) := by
          rw [← Category.assoc, hmap, Category.assoc, z.hr_source]
        _ = (aV ≫ kE) ≫ r := by rw [hV, Category.assoc]
        _ = (aV ≫ r') ≫ kA := by simp only [Category.assoc, hk]
    apply heA.hom_ext
    · exact hf
    · apply hsq.hom_ext
      · calc
          ((Spec.map (CommRingCat.ofHom (algebraMap K' L')) ≫ aU) ≫ A'.e) ≫ gC =
              ((Spec.map (CommRingCat.ofHom (algebraMap K' L')) ≫ aU) ≫ kA) ≫ A.e := by
                simp only [Category.assoc, heA.w]
          _ = ((aV ≫ r') ≫ kA) ≫ A.e := by rw [hf]
          _ = ((aV ≫ r') ≫ A'.e) ≫ gC := by simp only [Category.assoc, heA.w]
      · have hUbase : aU ≫ (A'.e ≫ f') =
            Spec.map (CommRingCat.ofHom (algebraMap R' K')) ≫ aS' := by
          dsimp only [aU]
          rw [TauCeti.AlgebraicGeometry.tensorProductChart_fst]
        have hVbase' : aV ≫ (E'.e ≫ f') =
            Spec.map (CommRingCat.ofHom (algebraMap R' L')) ≫ aS' := by
          dsimp only [aV]
          rw [TauCeti.AlgebraicGeometry.tensorProductChart_fst]
        have hRmap : Spec.map (CommRingCat.ofHom (algebraMap K' L')) ≫
            Spec.map (CommRingCat.ofHom (algebraMap R' K')) =
              Spec.map (CommRingCat.ofHom (algebraMap R' L')) := by
          rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]
        calc
          ((Spec.map (CommRingCat.ofHom (algebraMap K' L')) ≫ aU) ≫ A'.e) ≫ f' =
              Spec.map (CommRingCat.ofHom (algebraMap K' L')) ≫
                (Spec.map (CommRingCat.ofHom (algebraMap R' K')) ≫ aS') := by
                  simp only [Category.assoc, hUbase]
          _ = Spec.map (CommRingCat.ofHom (algebraMap R' L')) ≫ aS' := by
            rw [← Category.assoc, hRmap]
          _ = ((aV ≫ r') ≫ A'.e) ≫ f' := by
            simp only [Category.assoc, hr', hVbase']
  · exact hxV

end HodgeAtoms
