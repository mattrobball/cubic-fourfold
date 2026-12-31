module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.normalized_lci_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison_coherence

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.normalized_lci_base_change.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_comp_theta_base_change_inputs

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.affine_cotangent_base_change_chain_iso

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_comp_theta_base_change_assembly
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.data_leaf3_roof_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_dualizing_line_base_change.cotangent_lift_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_dualizing_line_base_change.projective_det_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_dualizing_line_base_change.normalized_affine_det_square
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.NaiveCotangentPulledImmersionFormallySmooth
import StacksFrontier.AlgebraicGeometry.RelativeCech.Basic

public section

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct

namespace HodgeAtoms

local notation "Line[" A "]" =>
  localDeterminantLine (LCICurveChart.p A) (LCICurveChart.i A) (LCICurveChart.d A)
    (LCICurveChart.smooth A) (LCICurveChart.positive A)
    (LCICurveChart.regular A) (LCICurveChart.conormalRank A)


/-- Apply the linear determinant square to the associated sheaves. -/
private theorem projective_det_tilde_square
    {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
    {K L T : CochainComplex (ModuleCat.{u} R) ℤ}
    {K' L' T' Z : CochainComplex (ModuleCat.{u} B) ℤ}
    {k k' l l' t₀ t₁ t₀' t₁' z₀ z₁ : ℕ} (hd : k = k')
    (hK : HasTwoTermProjectiveRanks K k (k - 1))
    (hL : HasTwoTermProjectiveRanks L l (l - 1))
    (hT : HasTwoTermProjectiveRanks T t₀ t₁)
    (b : T ⟶ K) (c : T ⟶ L) (f : K ⟶ L) [QuasiIso b] [QuasiIso c] [QuasiIso f]
    (hb₀ : Function.Surjective (b.f 0).hom) (hb₁ : Function.Surjective (b.f (-1)).hom)
    (hc₀ : Function.Surjective (c.f 0).hom) (hc₁ : Function.Surjective (c.f (-1)).hom)
    (H : Homotopy (b ≫ f) c)
    (hK' : HasTwoTermProjectiveRanks K' k' (k' - 1))
    (hL' : HasTwoTermProjectiveRanks L' l' (l' - 1))
    (hT' : HasTwoTermProjectiveRanks T' t₀' t₁')
    (b' : T' ⟶ K') (c' : T' ⟶ L') (f' : K' ⟶ L') [QuasiIso b'] [QuasiIso c'] [QuasiIso f']
    (hb₀' : Function.Surjective (b'.f 0).hom) (hb₁' : Function.Surjective (b'.f (-1)).hom)
    (hc₀' : Function.Surjective (c'.f 0).hom) (hc₁' : Function.Surjective (c'.f (-1)).hom)
    (H' : Homotopy (b' ≫ f') c')
    (W : (cochainComplexExtendScalars R B).obj K ≅ K')
    (v : (cochainComplexExtendScalars R B).obj L ⟶ L') [QuasiIso v]
    (hsq : (cochainComplexExtendScalars R B).map f ≫ v = W.hom ≫ f')
    (hZ : HasTwoTermProjectiveRanks Z z₀ z₁)
    (p : Z ⟶ (cochainComplexExtendScalars R B).obj L) (q : Z ⟶ L') [QuasiIso p] [QuasiIso q]
    (hp₀ : Function.Surjective (p.f 0).hom) (hp₁ : Function.Surjective (p.f (-1)).hom)
    (hq₀ : Function.Surjective (q.f 0).hom) (hq₁ : Function.Surjective (q.f (-1)).hom)
    (Hv : Homotopy (p ≫ v) q) :
    let X₀ := ((⋀[R]^k (K.X 0)) ⊗[R] Module.Dual R (⋀[R]^(k - 1) (K.X (-1))))
    let Y₀ := ((⋀[R]^l (L.X 0)) ⊗[R] Module.Dual R (⋀[R]^(l - 1) (L.X (-1))))
    let P₁ := ((⋀[B]^k (((cochainComplexExtendScalars R B).obj K).X 0)) ⊗[B] Module.Dual B (⋀[B]^(k - 1) (((cochainComplexExtendScalars R B).obj K).X (-1))))
    let Q₁ := ((⋀[B]^l (((cochainComplexExtendScalars R B).obj L).X 0)) ⊗[B] Module.Dual B (⋀[B]^(l - 1) (((cochainComplexExtendScalars R B).obj L).X (-1))))
    let P₂ := ((⋀[B]^k' (K'.X 0)) ⊗[B] Module.Dual B (⋀[B]^(k' - 1) (K'.X (-1))))
    let Q₂ := ((⋀[B]^l' (L'.X 0)) ⊗[B] Module.Dual B (⋀[B]^(l' - 1) (L'.X (-1))))
    let D₀ : X₀ ≃ₗ[R] Y₀ := affineTwoTermDetIso hK hL hT b c hb₀ hb₁ hc₀ hc₁
    let bcX : B ⊗[R] X₀ ≃ₗ[B] P₁ :=
      affineTwoTermDetSpaceBaseChange hK (hasTwoTermProjectiveRanks_extendScalars hK)
    let bcY : B ⊗[R] Y₀ ≃ₗ[B] Q₁ :=
      affineTwoTermDetSpaceBaseChange hL (hasTwoTermProjectiveRanks_extendScalars hL)
    let dW : P₁ ≃ₗ[B] P₂ :=
      (TensorProduct.congr ((HomologicalComplex.Hom.isoApp W 0).toLinearEquiv.exteriorPower k)
        (((HomologicalComplex.Hom.isoApp W (-1)).toLinearEquiv.exteriorPower (k - 1)).symm.dualMap) ≪≫ₗ
      (eqToIso (congrArg (fun n => ModuleCat.of B
        ((⋀[B]^n (K'.X 0)) ⊗[B] Module.Dual B (⋀[B]^(n - 1) (K'.X (-1))))) hd)).toLinearEquiv)
    let dV : Q₁ ≃ₗ[B] Q₂ := affineTwoTermDetIso (hasTwoTermProjectiveRanks_extendScalars hL)
      hL' hZ p q hp₀ hp₁ hq₀ hq₁
    let D' : P₂ ≃ₗ[B] Q₂ := affineTwoTermDetIso hK' hL' hT' b' c' hb₀' hb₁' hc₀' hc₁'
    ((TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
        (CommRingCat.ofHom (algebraMap R B))).app (ModuleCat.of R X₀) ≪≫
      (tilde.functor (CommRingCat.of B)).mapIso
        (ModuleCat.extendScalarsAlgebraMapIso (S := B) (ModuleCat.of R X₀) ≪≫
          (@LinearEquiv.toModuleIso B _ (B ⊗[R] X₀) P₁ inferInstance inferInstance inferInstance inferInstance bcX))).hom ≫
      ((tilde.functor (CommRingCat.of B)).mapIso (@LinearEquiv.toModuleIso B _ P₁ P₂ inferInstance inferInstance inferInstance inferInstance dW)).hom ≫
      ((tilde.functor (CommRingCat.of B)).mapIso (@LinearEquiv.toModuleIso B _ P₂ Q₂ inferInstance inferInstance inferInstance inferInstance D')).hom =
    (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap R B)))).map
        ((tilde.functor (CommRingCat.of R)).mapIso (@LinearEquiv.toModuleIso R _ X₀ Y₀ inferInstance inferInstance inferInstance inferInstance D₀)).hom ≫
      ((TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
          (CommRingCat.ofHom (algebraMap R B))).app (ModuleCat.of R Y₀) ≪≫
        (tilde.functor (CommRingCat.of B)).mapIso
          (ModuleCat.extendScalarsAlgebraMapIso (S := B) (ModuleCat.of R Y₀) ≪≫
            (@LinearEquiv.toModuleIso B _ (B ⊗[R] Y₀) Q₁ inferInstance inferInstance inferInstance inferInstance bcY))).hom ≫
      ((tilde.functor (CommRingCat.of B)).mapIso (@LinearEquiv.toModuleIso B _ Q₁ Q₂ inferInstance inferInstance inferInstance inferInstance dV)).hom := by
  have h := projective_det_square hd hK hL hT b c f hb₀ hb₁ hc₀ hc₁ H
    hK' hL' hT' b' c' f' hb₀' hb₁' hc₀' hc₁' H' W v hsq hZ p q hp₀ hp₁ hq₀ hq₁ Hv
  exact tildeDet_baseChange_mid _ _ _ _ _ _ h

/-- Compose the source and determinant squares of a comparison leg. -/
private theorem orientation_leg_square {C D : Type*} [Category C] [Category D]
    (G : C ⥤ D) {X Y P Q : C} {X₀ X₁ X₂ X' Y' P₀ Q₀ P' Q' : D}
    (c : X ≅ Y) (c' : X' ≅ Y') (a : X ≅ P) (b : Y ≅ Q) (d : P ≅ Q)
    (a' : X' ≅ P') (b' : Y' ≅ Q') (d' : P' ≅ Q') (θ : X₀ ≅ X')
    (r : X₀ ≅ X₁) (s : X₁ ≅ X₂) (t : G.obj X ≅ X₂)
    (p : G.obj P ≅ P₀) (q : G.obj Q ≅ Q₀) (w : P₀ ≅ P') (v : Q₀ ≅ Q')
    (hc : c = a ≪≫ d ≪≫ b.symm) (hc' : c' = a' ≪≫ d' ≪≫ b'.symm)
    (ha : (θ ≪≫ a').hom = r.hom ≫ s.hom ≫ t.inv ≫ G.map a.hom ≫ p.hom ≫ w.hom)
    (hm : p.hom ≫ w.hom ≫ d'.hom = G.map d.hom ≫ q.hom ≫ v.hom) :
    θ.hom ≫ c'.hom = r.hom ≫ s.hom ≫ t.inv ≫ G.map c.hom ≫
      (G.mapIso b ≪≫ q ≪≫ v ≪≫ b'.symm).hom := by
  subst c c'
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Functor.map_comp,
    Category.assoc] at ha ⊢
  rw [reassoc_of% ha, reassoc_of% hm]
  simp

/-- Cancel the common target isomorphism, transporting the second source
along equal affine maps. -/
private theorem orientation_ratio_cancel
    {X X' Y Y' : Scheme.{u}} (t : X' ⟶ X) (k : Y' ⟶ Y)
    {f g : X ⟶ Y} {f' g' : X' ⟶ Y'} (i : f = g) (i' : f' = g')
    (hf : f' ≫ k = t ≫ f) (hg : g' ≫ k = t ≫ g)
    {E : Y.Modules} {E' : Y'.Modules} (e : (Scheme.Modules.pullback k).obj E ≅ E')
    {A B : X.Modules} {A₀ A₁ A₂ A' B' : X'.Modules}
    (a : A ≅ B) (b : (Scheme.Modules.pullback f).obj E ≅ B)
    (a' : A' ≅ B') (b' : (Scheme.Modules.pullback f').obj E' ≅ B')
    (θ : A₀ ≅ A') (p : A₀ ≅ A₁) (q : A₁ ≅ A₂)
    (r : (Scheme.Modules.pullback t).obj A ≅ A₂)
    (z : (Scheme.Modules.pullback t).obj B ≅ B')
    (ha : θ.hom ≫ a'.hom = p.hom ≫ q.hom ≫ r.inv ≫
      (Scheme.Modules.pullback t).map a.hom ≫ z.hom)
    (hb : ((Scheme.Modules.pullback f').mapIso e).hom ≫ b'.hom =
      ((Scheme.Modules.pullbackComp f' k).app E).hom ≫
      ((Scheme.Modules.pullbackCongr hf).app E).hom ≫
      ((Scheme.Modules.pullbackComp t f).app E).inv ≫
      (Scheme.Modules.pullback t).map b.hom ≫ z.hom) :
    θ ≪≫ a' ≪≫ b'.symm ≪≫ (Scheme.Modules.pullbackCongr i').app E' =
      p ≪≫ q ≪≫ r.symm ≪≫
      (Scheme.Modules.pullback t).mapIso (a ≪≫ b.symm ≪≫ (Scheme.Modules.pullbackCongr i).app E) ≪≫
      (Scheme.Modules.pullbackComp t g).app E ≪≫
      (Scheme.Modules.pullbackCongr hg.symm).app E ≪≫
      ((Scheme.Modules.pullbackComp g' k).app E).symm ≪≫
      (Scheme.Modules.pullback g').mapIso e := by
  subst g g'
  rw [← pullbackCongr_app_symm hf E]
  have hi : (Scheme.Modules.pullbackCongr (rfl : f = f)).app E = Iso.refl _ :=
    Iso.ext (Stacks.AlgebraicGeometry.RelativeCech.pullbackCongr_refl f E)
  have hi' : (Scheme.Modules.pullbackCongr (rfl : f' = f')).app E' = Iso.refl _ :=
    Iso.ext (Stacks.AlgebraicGeometry.RelativeCech.pullbackCongr_refl f' E')
  rw [hi, hi']
  apply Iso.ext
  rw [← cancel_mono b'.hom]
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, Functor.mapIso_hom, Functor.map_comp,
    Category.assoc, Category.comp_id] at hb ⊢
  rw [hb]
  simp [ha]

set_option backward.isDefEq.respectTransparency.types false in
/-- Compatibility of the affine orientation comparison ratio (`affCompTheta`)
with normalized base-change comparisons on compatible affine presentations
connected by commuting ambient extension lifts. -/
@[blueprint "affine_orientation_comparison_base_change"]
theorem affCompTheta_ratio_baseChange
    {S C S' C' : Scheme.{u}} {f : C ⟶ S} {f' : C' ⟶ S'} {g : S' ⟶ S}
    (A E D : LCICurveChart f) (A' E' D' : LCICurveChart f')
    (kA : A'.W ⟶ A.W) (lA : A'.P ⟶ A.P) (hdA : A.d = A'.d)
    (kE : E'.W ⟶ E.W) (lE : E'.P ⟶ E.P) (hdE : E.d = E'.d)
    (kD : D'.W ⟶ D.W) (lD : D'.P ⟶ D.P) (hdD : D.d = D'.d)
    (r : E.W ⟶ A.W) (r' : E'.W ⟶ A'.W)
    (s : D.W ⟶ E.W) (s' : D'.W ⟶ E'.W)
    (θA : (Scheme.Modules.pullback kA).obj Line[A] ≅ Line[A'])
    (hθA : IsNormalizedLCIBaseChange g kA lA hdA θA)
    (θE : (Scheme.Modules.pullback kE).obj Line[E] ≅ Line[E'])
    (hθE : IsNormalizedLCIBaseChange g kE lE hdE θE)
    {R K L R' K' L' : Type u}
    [CommRing R] [CommRing K] [CommRing L] [CommRing R'] [CommRing K'] [CommRing L']
    [Algebra R K] [Algebra R L] [Algebra K L] [IsScalarTower R K L] [Algebra.Etale K L]
    [Algebra R' K'] [Algebra R' L'] [Algebra K' L'] [IsScalarTower R' K' L'] [Algebra.Etale K' L']
    [Algebra R R'] [Algebra K K'] [Algebra L L']
    [Algebra R K'] [Algebra R L'] [Algebra K L']
    [IsScalarTower R R' K'] [IsScalarTower R K K']
    [IsScalarTower R R' L'] [IsScalarTower R L L']
    [IsScalarTower K L L'] [IsScalarTower K K' L']
    {aS : Spec (CommRingCat.of R) ⟶ S} {aS' : Spec (CommRingCat.of R') ⟶ S'}
    [IsOpenImmersion aS] [IsOpenImmersion aS']
    (U : AffineLCIChartPresentation A (B := K) aS)
    (V : AffineLCIChartPresentation E (B := L) aS)
    (T : AffineLCIChartPresentation D (B := L) aS)
    (U' : AffineLCIChartPresentation A' (B := K') aS')
    (V' : AffineLCIChartPresentation E' (B := L') aS')
    (T' : AffineLCIChartPresentation D' (B := L') aS')
    (φU : U.extension.Hom U'.extension)
    (φV : V.extension.Hom V'.extension)
    (φT : T.extension.Hom T'.extension)
    (liftU : U.extension.Hom T.extension) (liftV : V.extension.Hom T.extension)
    (liftU' : U'.extension.Hom T'.extension) (liftV' : V'.extension.Hom T'.extension)
    (hS : aS' ≫ g = Spec.map (CommRingCat.ofHom (algebraMap R R')) ≫ aS)
    (hPA : U'.ambient ≫ lA = Spec.map (CommRingCat.ofHom φU.toRingHom) ≫ U.ambient)
    (hWA : U'.source ≫ kA = Spec.map (CommRingCat.ofHom (algebraMap K K')) ≫ U.source)
    (hPE : V'.ambient ≫ lE = Spec.map (CommRingCat.ofHom φV.toRingHom) ≫ V.ambient)
    (hWE : V'.source ≫ kE = Spec.map (CommRingCat.ofHom (algebraMap L L')) ≫ V.source)
    (hPD : T'.ambient ≫ lD = Spec.map (CommRingCat.ofHom φT.toRingHom) ≫ T.ambient)
    (hWD : T'.source ≫ kD = Spec.map (CommRingCat.ofHom (algebraMap L L')) ≫ T.source)
    (hv : T.source ≫ s = V.source)
    (hv' : T'.source ≫ s' = V'.source)
    (hr_src : Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫ U.source = V.source ≫ r)
    (hr'_src : Spec.map (CommRingCat.ofHom (algebraMap K' L')) ≫ U'.source = V'.source ≫ r')
    (hliftU : liftU'.comp φU = φT.comp liftU)
    (hliftV : liftV'.comp φV = φT.comp liftV) :
    let ρL := Spec.map (CommRingCat.ofHom (algebraMap L L'))
    let hId : Spec.map (CommRingCat.ofHom (algebraMap L L)) ≫ V.source = V.source := by
      rw [Algebra.algebraMap_self]
      change Spec.map (𝟙 (CommRingCat.of L)) ≫ V.source = V.source
      simp
    let hId' : Spec.map (CommRingCat.ofHom (algebraMap L' L')) ≫ V'.source = V'.source := by
      rw [Algebra.algebraMap_self]
      change Spec.map (𝟙 (CommRingCat.of L')) ≫ V'.source = V'.source
      simp
    let hUT : Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫ U.source = T.source ≫ (s ≫ r) := by
      rw [← Category.assoc, hv, hr_src]
    let hU'T' : Spec.map (CommRingCat.ofHom (algebraMap K' L')) ≫ U'.source =
        T'.source ≫ (s' ≫ r') := by
      rw [← Category.assoc, hv', hr'_src]
    let cUT := affCompTheta U T (s ≫ r) hUT liftU
    let cVT := affCompTheta V T s (hId.trans hv.symm) liftV
    let cU'T' := affCompTheta U' T' (s' ≫ r') hU'T' liftU'
    let cV'T' := affCompTheta V' T' s' (hId'.trans hv'.symm) liftV'
    let hKL_sq : (Spec.map (CommRingCat.ofHom (algebraMap K' L')) ≫ U'.source) ≫ kA =
        ρL ≫ (Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫ U.source) := by
      rw [Category.assoc, hWA, ← Category.assoc, ← Category.assoc]
      congr 1
      rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
      congr 2
      ext a
      simp [← IsScalarTower.algebraMap_apply]
    (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap K' L')) ≫ U'.source)).mapIso θA ≪≫
        cU'T' ≪≫ cV'T'.symm ≪≫ (Scheme.Modules.pullbackCongr hId').app Line[E'] =
      (Scheme.Modules.pullbackComp
          (Spec.map (CommRingCat.ofHom (algebraMap K' L')) ≫ U'.source) kA).app Line[A] ≪≫
        (Scheme.Modules.pullbackCongr hKL_sq).app Line[A] ≪≫
        ((Scheme.Modules.pullbackComp ρL
          (Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫ U.source)).app Line[A]).symm ≪≫
        (Scheme.Modules.pullback ρL).mapIso
          (cUT ≪≫ cVT.symm ≪≫ (Scheme.Modules.pullbackCongr hId).app Line[E]) ≪≫
        (Scheme.Modules.pullbackComp ρL V.source).app Line[E] ≪≫
        (Scheme.Modules.pullbackCongr hWE.symm).app Line[E] ≪≫
        ((Scheme.Modules.pullbackComp V'.source kE).app Line[E]).symm ≪≫
        (Scheme.Modules.pullback V'.source).mapIso θE := by
  intro ρL hId hId' hUT hU'T' cUT cVT cU'T' cV'T' hKL_sq
  -- The two normalized comparisons give isomorphisms on the source terms.
  have hAnorm := (isNormalizedLCIBaseChange_iff g kA lA hdA θA).mp hθA
  obtain ⟨eA₀, eA₁, hnA, hqA, hdetA, htestA⟩ := hAnorm
  have hAaff := htestA U U' φU hS hPA hWA
  have hEnorm := (isNormalizedLCIBaseChange_iff g kE lE hdE θE).mp hθE
  obtain ⟨eE₀, eE₁, hnE, hqE, hdetE, htestE⟩ := hEnorm
  have hEaff := htestE V V' φV hS hPE hWE
  have iso_of_triangle {X Y Z : (Spec (CommRingCat.of K')).Modules}
      (i : X ≅ Z) (j : X ≅ Y) (m : Y ⟶ Z) (h : i.hom = j.hom ≫ m) : IsIso m := by
    have : IsIso (j.hom ≫ m) := h ▸ inferInstance
    exact IsIso.of_isIso_comp_left j.hom m
  have iso_of_triangle' {X Y Z : (Spec (CommRingCat.of L')).Modules}
      (i : X ≅ Z) (j : X ≅ Y) (m : Y ⟶ Z) (h : i.hom = j.hom ≫ m) : IsIso m := by
    have : IsIso (j.hom ≫ m) := h ▸ inferInstance
    exact IsIso.of_isIso_comp_left j.hom m
  have hA₀ : IsIso (ModuleCat.ofHom ((Algebra.Extension.CotangentSpace.map φU).liftBaseChange K')) := by
    have : IsIso ((tilde.functor (CommRingCat.of K')).map
        (ModuleCat.ofHom ((Algebra.Extension.CotangentSpace.map φU).liftBaseChange K'))) :=
      iso_of_triangle _ _ _ hAaff.1
    exact (tilde.fullyFaithfulFunctor (R := CommRingCat.of K')).isIso_of_isIso_map _
  have hA₁ : IsIso (ModuleCat.ofHom ((Algebra.Extension.Cotangent.map φU).liftBaseChange K')) := by
    have : IsIso ((tilde.functor (CommRingCat.of K')).map
        (ModuleCat.ofHom ((Algebra.Extension.Cotangent.map φU).liftBaseChange K'))) :=
      iso_of_triangle _ _ _ hAaff.2
    exact (tilde.fullyFaithfulFunctor (R := CommRingCat.of K')).isIso_of_isIso_map _
  have hE₀ : IsIso (ModuleCat.ofHom ((Algebra.Extension.CotangentSpace.map φV).liftBaseChange L')) := by
    have : IsIso ((tilde.functor (CommRingCat.of L')).map
        (ModuleCat.ofHom ((Algebra.Extension.CotangentSpace.map φV).liftBaseChange L'))) :=
      iso_of_triangle' _ _ _ hEaff.1
    exact (tilde.fullyFaithfulFunctor (R := CommRingCat.of L')).isIso_of_isIso_map _
  have hE₁ : IsIso (ModuleCat.ofHom ((Algebra.Extension.Cotangent.map φV).liftBaseChange L')) := by
    have : IsIso ((tilde.functor (CommRingCat.of L')).map
        (ModuleCat.ofHom ((Algebra.Extension.Cotangent.map φV).liftBaseChange L'))) :=
      iso_of_triangle' _ _ _ hEaff.2
    exact (tilde.fullyFaithfulFunctor (R := CommRingCat.of L')).isIso_of_isIso_map _
  have hKL : ∀ x : K, algebraMap L L' (algebraMap K L x) =
      algebraMap K' L' (algebraMap K K' x) := by
    intro x
    rw [← IsScalarTower.algebraMap_apply K L L', ← IsScalarTower.algebraMap_apply K K' L']
  have hUring : ∀ x : U.extension.Ring,
      φT.toRingHom (liftU.toRingHom x) = liftU'.toRingHom (φU.toRingHom x) := by
    intro x
    have h := congrArg (fun q => q.toRingHom x) hliftU
    simpa only [Algebra.Extension.Hom.comp_toRingHom, RingHom.comp_apply] using h.symm
  have hVring : ∀ x : V.extension.Ring,
      φT.toRingHom (liftV.toRingHom x) = liftV'.toRingHom (φV.toRingHom x) := by
    intro x
    have h := congrArg (fun q => q.toRingHom x) hliftV
    simpa only [Algebra.Extension.Hom.comp_toRingHom, RingHom.comp_apply] using h.symm
  have hUcot := extension_cotangent_map_comm U.extension U'.extension T.extension T'.extension
    φU φT liftU liftU' hKL hUring
  have hVcot := extension_cotangent_map_comm V.extension V'.extension T.extension T'.extension
    φV φT liftV liftV' (fun x => by simp) hVring
  let uA₀ := asIso (ModuleCat.ofHom ((Algebra.Extension.CotangentSpace.map φU).liftBaseChange K'))
  let uA₁ := asIso (ModuleCat.ofHom ((Algebra.Extension.Cotangent.map φU).liftBaseChange K'))
  let uE₀ := asIso (ModuleCat.ofHom ((Algebra.Extension.CotangentSpace.map φV).liftBaseChange L'))
  let uE₁ := asIso (ModuleCat.ofHom ((Algebra.Extension.Cotangent.map φV).liftBaseChange L'))
  obtain ⟨τA₀, hτA₀⟩ := exists_iterated_baseChange_iso hKL U.extension.CotangentSpace
  obtain ⟨τA₁, hτA₁⟩ := exists_iterated_baseChange_iso hKL U.extension.Cotangent
  obtain ⟨WA, hWA₀, hWA₁⟩ := exists_cotangent_chainIso_twoStep (L := L) (L' := L')
    U.extension U'.extension φU uA₀ rfl uA₁ rfl τA₀ hτA₀ τA₁ hτA₁
  have hLL : ∀ x : L, algebraMap L L' (algebraMap L L x) =
      algebraMap L' L' (algebraMap L L' x) := by simp
  obtain ⟨τE₀, hτE₀⟩ := exists_iterated_baseChange_iso hLL V.extension.CotangentSpace
  obtain ⟨τE₁, hτE₁⟩ := exists_iterated_baseChange_iso hLL V.extension.Cotangent
  obtain ⟨WE, hWE₀, hWE₁⟩ := exists_cotangent_chainIso_twoStep (L := L) (L' := L')
    V.extension V'.extension φV uE₀ rfl uE₁ rfl τE₀ hτE₀ τE₁ hτE₁

  have hRel : (ComplexShape.up ℤ).Rel (-1) 0 := by simp
  -- Extract the four roofs and the formulas for their orientation comparisons.
  have hVT := hId.trans hv.symm
  have hV'T' := hId'.trans hv'.symm
  have := A.smooth
  have := E.smooth
  have := D.smooth
  have := U.sourceOpen
  have := U.ambientOpen
  have := U.smooth
  have := V.sourceOpen
  have := V.ambientOpen
  have := V.smooth
  have := T.sourceOpen
  have := T.ambientOpen
  have := T.smooth
  have normA := affine_orientation_comparison aS (s ≫ r) A.p D.p A.d D.d A.positive
    D.positive A.i D.i A.regular D.regular A.conormalRank D.conormalRank
    U.source T.source hUT U.extension T.extension U.ambient T.ambient
    U.overBase T.overBase U.cartesian T.cartesian liftU
  have hCA := normA.1.1
  have hDA := normA.1.2.1
  have := normA.1.2.2.1
  have := normA.1.2.2.2.1
  have := normA.1.2.2.2.2.1
  have := normA.1.2.2.2.2.2.1
  have := normA.1.2.2.2.2.2.2.1
  have := normA.1.2.2.2.2.2.2.2.1
  have := normA.1.2.2.2.2.2.2.2.2.1
  have := normA.1.2.2.2.2.2.2.2.2.2
  refine Exists.elim (normA.2 hCA hDA).1 fun fA hf => ?_
  have hfA := hf.1
  have hfAq := hf.2.1
  refine Exists.elim hf.2.2 fun tA h =>
    Exists.elim h fun tA0 h => Exists.elim h fun tA1 h =>
    Exists.elim h fun htA h => Exists.elim h fun mbA h => Exists.elim h fun mcA h =>
    Exists.elim h fun hmbA h => Exists.elim h fun hmcA h =>
    Exists.elim h fun bA h => Exists.elim h fun cA h => ?_
  have hbAq := h.1
  have hcAq := h.2.1
  have hbA0 := h.2.2.1
  have hbA1 := h.2.2.2.1
  have hcA0 := h.2.2.2.2.1
  have hcA1 := h.2.2.2.2.2.1
  refine Nonempty.elim h.2.2.2.2.2.2 fun HA => ?_
  have specA := affCompTheta_spec U T (s ≫ r) hUT liftU hCA hDA liftU
    fA tA tA0 tA1 htA mbA mcA hmbA hmcA bA cA hbA0 hbA1 hcA0 hcA1 hfA HA
  have normE := affine_orientation_comparison aS s E.p D.p E.d D.d E.positive
    D.positive E.i D.i E.regular D.regular E.conormalRank D.conormalRank
    V.source T.source hVT V.extension T.extension V.ambient T.ambient
    V.overBase T.overBase V.cartesian T.cartesian liftV
  have hCE := normE.1.1
  have hDE := normE.1.2.1
  have := normE.1.2.2.1
  have := normE.1.2.2.2.1
  have := normE.1.2.2.2.2.1
  have := normE.1.2.2.2.2.2.1
  have := normE.1.2.2.2.2.2.2.1
  have := normE.1.2.2.2.2.2.2.2.1
  have := normE.1.2.2.2.2.2.2.2.2.1
  have := normE.1.2.2.2.2.2.2.2.2.2
  refine Exists.elim (normE.2 hCE hDE).1 fun fE hf => ?_
  have hfE := hf.1
  have hfEq := hf.2.1
  refine Exists.elim hf.2.2 fun tE h =>
    Exists.elim h fun tE0 h => Exists.elim h fun tE1 h =>
    Exists.elim h fun htE h => Exists.elim h fun mbE h => Exists.elim h fun mcE h =>
    Exists.elim h fun hmbE h => Exists.elim h fun hmcE h =>
    Exists.elim h fun bE h => Exists.elim h fun cE h => ?_
  have hbEq := h.1
  have hcEq := h.2.1
  have hbE0 := h.2.2.1
  have hbE1 := h.2.2.2.1
  have hcE0 := h.2.2.2.2.1
  have hcE1 := h.2.2.2.2.2.1
  refine Nonempty.elim h.2.2.2.2.2.2 fun HE => ?_
  have specE := affCompTheta_spec V T s hVT liftV hCE hDE liftV
    fE tE tE0 tE1 htE mbE mcE hmbE hmcE bE cE hbE0 hbE1 hcE0 hcE1 hfE HE
  have := A'.smooth
  have := E'.smooth
  have := D'.smooth
  have := U'.sourceOpen
  have := U'.ambientOpen
  have := U'.smooth
  have := V'.sourceOpen
  have := V'.ambientOpen
  have := V'.smooth
  have := T'.sourceOpen
  have := T'.ambientOpen
  have := T'.smooth
  have normA' := affine_orientation_comparison aS' (s' ≫ r') A'.p D'.p A'.d D'.d A'.positive
    D'.positive A'.i D'.i A'.regular D'.regular A'.conormalRank D'.conormalRank
    U'.source T'.source hU'T' U'.extension T'.extension U'.ambient T'.ambient
    U'.overBase T'.overBase U'.cartesian T'.cartesian liftU'
  have hCA' := normA'.1.1
  have hDA' := normA'.1.2.1
  have := normA'.1.2.2.1
  have := normA'.1.2.2.2.1
  have := normA'.1.2.2.2.2.1
  have := normA'.1.2.2.2.2.2.1
  have := normA'.1.2.2.2.2.2.2.1
  have := normA'.1.2.2.2.2.2.2.2.1
  have := normA'.1.2.2.2.2.2.2.2.2.1
  have := normA'.1.2.2.2.2.2.2.2.2.2
  refine Exists.elim (normA'.2 hCA' hDA').1 fun fA' hf => ?_
  have hfA' := hf.1
  have hfA'q := hf.2.1
  refine Exists.elim hf.2.2 fun tA' h =>
    Exists.elim h fun tA'0 h => Exists.elim h fun tA'1 h =>
    Exists.elim h fun htA' h => Exists.elim h fun mbA' h => Exists.elim h fun mcA' h =>
    Exists.elim h fun hmbA' h => Exists.elim h fun hmcA' h =>
    Exists.elim h fun bA' h => Exists.elim h fun cA' h => ?_
  have hbA'q := h.1
  have hcA'q := h.2.1
  have hbA'0 := h.2.2.1
  have hbA'1 := h.2.2.2.1
  have hcA'0 := h.2.2.2.2.1
  have hcA'1 := h.2.2.2.2.2.1
  refine Nonempty.elim h.2.2.2.2.2.2 fun HA' => ?_
  have specA' := affCompTheta_spec U' T' (s' ≫ r') hU'T' liftU' hCA' hDA' liftU'
    fA' tA' tA'0 tA'1 htA' mbA' mcA' hmbA' hmcA' bA' cA' hbA'0 hbA'1 hcA'0 hcA'1 hfA' HA'
  have normE' := affine_orientation_comparison aS' s' E'.p D'.p E'.d D'.d E'.positive
    D'.positive E'.i D'.i E'.regular D'.regular E'.conormalRank D'.conormalRank
    V'.source T'.source hV'T' V'.extension T'.extension V'.ambient T'.ambient
    V'.overBase T'.overBase V'.cartesian T'.cartesian liftV'
  have hCE' := normE'.1.1
  have hDE' := normE'.1.2.1
  have := normE'.1.2.2.1
  have := normE'.1.2.2.2.1
  have := normE'.1.2.2.2.2.1
  have := normE'.1.2.2.2.2.2.1
  have := normE'.1.2.2.2.2.2.2.1
  have := normE'.1.2.2.2.2.2.2.2.1
  have := normE'.1.2.2.2.2.2.2.2.2.1
  have := normE'.1.2.2.2.2.2.2.2.2.2
  refine Exists.elim (normE'.2 hCE' hDE').1 fun fE' hf => ?_
  have hfE' := hf.1
  have hfE'q := hf.2.1
  refine Exists.elim hf.2.2 fun tE' h =>
    Exists.elim h fun tE'0 h => Exists.elim h fun tE'1 h =>
    Exists.elim h fun htE' h => Exists.elim h fun mbE' h => Exists.elim h fun mcE' h =>
    Exists.elim h fun hmbE' h => Exists.elim h fun hmcE' h =>
    Exists.elim h fun bE' h => Exists.elim h fun cE' h => ?_
  have hbE'q := h.1
  have hcE'q := h.2.1
  have hbE'0 := h.2.2.1
  have hbE'1 := h.2.2.2.1
  have hcE'0 := h.2.2.2.2.1
  have hcE'1 := h.2.2.2.2.2.1
  refine Nonempty.elim h.2.2.2.2.2.2 fun HE' => ?_
  have specE' := affCompTheta_spec V' T' s' hV'T' liftV' hCE' hDE' liftV'
    fE' tE' tE'0 tE'1 htE' mbE' mcE' hmbE' hmcE' bE' cE' hbE'0 hbE'1 hcE'0 hcE'1 hfE' HE'
  -- Both lifts induce the same target map. The first square shows it is
  -- a quasi-isomorphism, so one roof suffices for the two legs.
  obtain ⟨v, hv₀, hv₁⟩ := exists_cotangent_target_map T.extension T'.extension φT
  have sqA := cotangent_lift_square U.extension U'.extension T.extension T'.extension
    φU φT liftU liftU' uA₀ rfl uA₁ rfl τA₀ hτA₀ τA₁ hτA₁ hUcot.1 hUcot.2
    WA v hWA₀ hWA₁ hv₀ hv₁ fA hfA.1 hfA.2 fA' hfA'.1 hfA'.2
  have sqE := cotangent_lift_square V.extension V'.extension T.extension T'.extension
    φV φT liftV liftV' uE₀ rfl uE₁ rfl τE₀ hτE₀ τE₁ hτE₁ hVcot.1 hVcot.2
    WE v hWE₀ hWE₁ hv₀ hv₁ fE hfE.1 hfE.2 fE' hfE'.1 hfE'.2
  have hbc : QuasiIso ((cochainComplexExtendScalars L L').map fA) :=
    Stacks.NaiveCotangentPulledImmersion.quasiIso_extendScalars_map (algebraMap L L') fA
      (fun j i h => ModuleCat.isZero_iff_subsingleton.mpr (hCA.support j i h))
      (fun j i h => ModuleCat.isZero_iff_subsingleton.mpr (hDA.support j i h)) (hP := hDA.projective₀)
  have hcomp : QuasiIso ((cochainComplexExtendScalars L L').map fA ≫ v) := by
    rw [sqA]
    infer_instance
  have hvq := quasiIso_of_comp_left ((cochainComplexExtendScalars L L').map fA) v
  refine Exists.elim (affineTwoTermDetIso_roof_exists L' (hasTwoTermProjectiveRanks_extendScalars hDA) hDA' v) fun Z h =>
    Exists.elim h fun z₀ h => Exists.elim h fun z₁ h => Exists.elim h fun hZ h =>
    Exists.elim h fun p h => Exists.elim h fun q h => ?_
  have hp := h.1
  have hq := h.2.1
  have hp₀ := h.2.2.1
  have hp₁ := h.2.2.2.1
  have hq₀ := h.2.2.2.2.1
  have hq₁ := h.2.2.2.2.2.1
  refine Nonempty.elim h.2.2.2.2.2.2 fun Hv => ?_
  have hLL_sq : (Spec.map (CommRingCat.ofHom (algebraMap L' L')) ≫ V'.source) ≫ kE =
      ρL ≫ (Spec.map (CommRingCat.ofHom (algebraMap L L)) ≫ V.source) := by
    rw [hId, hId']
    exact hWE
  -- Paste each determinant square with its chart square and cancel the target.
  have midA := projective_det_tilde_square hdA
    hCA hDA htA bA cA fA hbA0 hbA1 hcA0 hcA1 HA
    hCA' hDA' htA' bA' cA' fA' hbA'0 hbA'1 hcA'0 hcA'1 HA'
    WA v sqA hZ p q hp₀ hp₁ hq₀ hq₁ Hv
  have srcA₀ := normalized_affine_det_square
    (M₀ := ModuleCat.of K U.extension.CotangentSpace) (M₁ := ModuleCat.of K U.extension.Cotangent)
    (M₀' := ModuleCat.of K' U'.extension.CotangentSpace) (M₁' := ModuleCat.of K' U'.extension.Cotangent)
    A A' kA hdA θA hKL U.source U'.source hWA
    hKL_sq uA₀ uA₁ τA₀ hτA₀ τA₁ hτA₁ hCA hCA'
    (HomologicalComplex.doubleXIso₁ (ModuleCat.ofHom (U.extension.cotangentComplex.baseChange L))
      hRel (by decide)).symm
    (HomologicalComplex.doubleXIso₀ (ModuleCat.ofHom (U.extension.cotangentComplex.baseChange L))
      hRel).symm
    (HomologicalComplex.doubleXIso₁ (ModuleCat.ofHom (U'.extension.cotangentComplex.baseChange L'))
      hRel (by decide)).symm
    (HomologicalComplex.doubleXIso₀ (ModuleCat.ofHom (U'.extension.cotangentComplex.baseChange L'))
      hRel).symm WA hWA₀ hWA₁
  have srcA₁ := srcA₀ eA₀ eA₁ hnA hqA hdetA
  have srcA := srcA₁ _ _ _ _ hAaff.1 hAaff.2
  have legA := orientation_leg_square (Scheme.Modules.pullback ρL)
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ specA specA' srcA midA
  have midE := projective_det_tilde_square hdE
    hCE hDE htE bE cE fE hbE0 hbE1 hcE0 hcE1 HE
    hCE' hDE' htE' bE' cE' fE' hbE'0 hbE'1 hcE'0 hcE'1 HE'
    WE v sqE hZ p q hp₀ hp₁ hq₀ hq₁ Hv
  have srcE₀ := normalized_affine_det_square
    (M₀ := ModuleCat.of L V.extension.CotangentSpace) (M₁ := ModuleCat.of L V.extension.Cotangent)
    (M₀' := ModuleCat.of L' V'.extension.CotangentSpace) (M₁' := ModuleCat.of L' V'.extension.Cotangent)
    E E' kE hdE θE hLL V.source V'.source hWE
    hLL_sq uE₀ uE₁ τE₀ hτE₀ τE₁ hτE₁ hCE hCE'
    (HomologicalComplex.doubleXIso₁ (ModuleCat.ofHom (V.extension.cotangentComplex.baseChange L))
      hRel (by decide)).symm
    (HomologicalComplex.doubleXIso₀ (ModuleCat.ofHom (V.extension.cotangentComplex.baseChange L))
      hRel).symm
    (HomologicalComplex.doubleXIso₁ (ModuleCat.ofHom (V'.extension.cotangentComplex.baseChange L'))
      hRel (by decide)).symm
    (HomologicalComplex.doubleXIso₀ (ModuleCat.ofHom (V'.extension.cotangentComplex.baseChange L'))
      hRel).symm WE hWE₀ hWE₁
  have srcE₁ := srcE₀ eE₀ eE₁ hnE hqE hdetE
  have srcE := srcE₁ _ _ _ _ hEaff.1 hEaff.2
  have legE := orientation_leg_square (Scheme.Modules.pullback ρL)
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ specE specE' srcE midE
  exact orientation_ratio_cancel ρL kE hId hId' hLL_sq hWE θE cUT cVT cU'T' cV'T'
    _ _ _ _ _ legA legE

end HodgeAtoms
