module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.hyperplane_class_data
public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.fixed_point_restrictions.exceptional_fixed_point_restriction.flat_pullback_inclusion_section_cancel
import HodgeAtoms.Nodes.pullback_obj_unit_iso_pullback_sections_le

public noncomputable section

namespace HodgeAtoms

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Bundle
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry MonObj Bundle

set_option quotPrecheck false

universe u

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "Wbl[" X "," I "]" => Bl[X ⊗ Pline, C[X,I]]
local notation "E[" X "," I "]" => (C[X,I]).exceptionalDivisor
local notation "D̂[" X "," I "]" =>
  Over.mk ((E[X,I]).subschemeι ≫ (C[X,I]).blowUpπ ≫ (X ⊗ Pline).hom)


/-- A complex point whose underlying point lies in `O` factors through `O`. -/
private theorem pointLeft_top_le {Y : Over S} (z : ComplexPoint Y) {O : Y.left.Opens}
    (h : z.underlying ∈ O) : ⊤ ≤ z.left ⁻¹ᵁ O := by
  intro p _
  have hp : p = IsLocalRing.closedPoint ℂ := @Subsingleton.elim (PrimeSpectrum ℂ) _ p _
  subst hp
  exact h

/-- Preimage of an open along a composite equal to a given map. -/
private theorem top_le_preimage_comp {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C) (k : A ⟶ C)
    (hfg : f ≫ g = k) {O : C.Opens} (hO : ⊤ ≤ k ⁻¹ᵁ O) : ⊤ ≤ f ⁻¹ᵁ (g ⁻¹ᵁ O) := by
  subst hfg
  intro p hp
  have := hO hp
  simpa using this

/-- Composition of `appLE` maps. -/
private theorem appLE_appLE {Z Y X : Scheme.{u}} (f : Z ⟶ Y) (g : Y ⟶ X) (U : X.Opens)
    (V' : Y.Opens) (W : Z.Opens) (e₁ : V' ≤ g ⁻¹ᵁ U) (e₂ : W ≤ f ⁻¹ᵁ V') (s : Γ(X, U)) :
    f.appLE V' W e₂ (g.appLE U V' e₁ s) =
      (f ≫ g).appLE U W (e₂.trans ((TopologicalSpace.Opens.map f.base).map (homOfLE e₁)).le) s :=
  RingHom.congr_fun (congrArg CommRingCat.Hom.hom
    (Scheme.Hom.appLE_comp_appLE f g U V' W e₁ e₂)) s

/-- `appLE` along equal morphisms. -/
private theorem appLE_eq_of_eq {Z X : Scheme.{u}} {f g : Z ⟶ X} (h : f = g) (U : X.Opens)
    (V : Z.Opens) (e₁ : V ≤ f ⁻¹ᵁ U) (e₂ : V ≤ g ⁻¹ᵁ U) (s : Γ(X, U)) :
    f.appLE U V e₁ s = g.appLE U V e₂ s := by
  subst h
  rfl

/-- The common open of the two pullbacks on the divisor lies over the common open upstairs. -/
private theorem inf_preimage_le_preimage {W D TW TD : Scheme.{u}} {aW qW : TW ⟶ W}
    {aD qD : TD ⟶ D} {j : D ⟶ W} {tj : TD ⟶ TW} (ha : aD ≫ j = tj ≫ aW)
    (hq : qD ≫ j = tj ≫ qW) {V : W.Opens} {V' : D.Opens} (hV' : V' ≤ j ⁻¹ᵁ V) :
    qD ⁻¹ᵁ V' ⊓ aD ⁻¹ᵁ V' ≤ tj ⁻¹ᵁ (qW ⁻¹ᵁ V ⊓ aW ⁻¹ᵁ V) := by
  rintro p ⟨hpq, hpa⟩
  refine ⟨?_, ?_⟩
  · have h1 : j (qD p) ∈ V := hV' hpq
    have h2 : (qD ≫ j) p = (tj ≫ qW) p := by rw [hq]
    simp only [Scheme.Hom.comp_apply] at h2
    show qW (tj p) ∈ V
    rw [← h2]; exact h1
  · have h1 : j (aD p) ∈ V := hV' hpa
    have h2 : (aD ≫ j) p = (tj ≫ aW) p := by rw [ha]
    simp only [Scheme.Hom.comp_apply] at h2
    show aW (tj p) ∈ V
    rw [← h2]; exact h1

/-- Transport of a scaling law along the pullback square `tj`: if `ψ` scales the pulled-back
section `s` by `b`, the induced map on the divisor scales the pulled-back `j^* s` by `tj^* b`. -/
private theorem transported_law {W D TW TD : Scheme.{u}} (aW qW : TW ⟶ W) (aD qD : TD ⟶ D)
    (j : D ⟶ W) (tj : TD ⟶ TW) (ha : aD ≫ j = tj ≫ aW) (hq : qD ≫ j = tj ≫ qW)
    (L : W.Modules) (ψ : (Scheme.Modules.pullback aW).obj L ⟶ (Scheme.Modules.pullback qW).obj L)
    (Φ : (Scheme.Modules.pullback aD).obj ((Scheme.Modules.pullback j).obj L) ⟶
      (Scheme.Modules.pullback qD).obj ((Scheme.Modules.pullback j).obj L))
    (hΦ : Φ =
      (Scheme.Modules.pullbackComp aD j).hom.app L ≫
        (Scheme.Modules.pullbackCongr ha).hom.app L ≫
        (Scheme.Modules.pullbackComp tj aW).inv.app L ≫
        (Scheme.Modules.pullback tj).map ψ ≫
        (Scheme.Modules.pullbackComp tj qW).hom.app L ≫
        (Scheme.Modules.pullbackCongr hq.symm).hom.app L ≫
        (Scheme.Modules.pullbackComp qD j).inv.app L)
    {V : W.Opens} {U : TW.Opens} (hUa : U ≤ aW ⁻¹ᵁ V) (hUq : U ≤ qW ⁻¹ᵁ V)
    (s : Γ(L, V)) (b : Γ(TW, U))
    (hlaw : ψ.app U (aW.pullbackSectionsLE L V U hUa s) =
      b • qW.pullbackSectionsLE L V U hUq s)
    (V' : D.Opens) (hV' : V' ≤ j ⁻¹ᵁ V) (U' : TD.Opens) (h1 : U' ≤ aD ⁻¹ᵁ V')
    (h2 : U' ≤ qD ⁻¹ᵁ V') (h3 : U' ≤ tj ⁻¹ᵁ U) :
    Φ.app U' (aD.pullbackSectionsLE _ V' U' h1 (j.pullbackSectionsLE L V V' hV' s)) =
      tj.appLE U U' h3 b • qD.pullbackSectionsLE _ V' U' h2 (j.pullbackSectionsLE L V V' hV' s) := by
  subst hΦ
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
  rw [Scheme.Hom.pullbackSectionsLE_comp_hom, Scheme.Hom.pullbackSectionsLE_congr]
  rw [Scheme.Hom.pullbackSectionsLE_comp aW L V tj U hUa h3]
  rw [Scheme.Hom.pullbackSectionsLE_naturality, hlaw, map_smulₛₗ]
  rw [Scheme.Modules.Hom.app_smul, Scheme.Hom.pullbackSectionsLE_comp_hom,
    Scheme.Modules.Hom.app_smul, Scheme.Hom.pullbackSectionsLE_congr,
    Scheme.Modules.Hom.app_smul, Scheme.Hom.pullbackSectionsLE_comp j L V qD V' hV' h2]

/-- Evaluation of the scaling law on an arbitrary local section `e` of `j^* L` at a point `zp`
whose two images agree: write `e` near the point as `d • j^* s`; the two evaluations of `d`
agree, so the scalar is the evaluation of `tj^* b`. -/
private theorem frame_eval_of_law {Spt W D TW TD : Scheme.{u}} (aW qW : TW ⟶ W)
    (aD qD : TD ⟶ D) (j : D ⟶ W) (tj : TD ⟶ TW) (L : W.Modules)
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible W L]
    (Φ : (Scheme.Modules.pullback aD).obj ((Scheme.Modules.pullback j).obj L) ⟶
      (Scheme.Modules.pullback qD).obj ((Scheme.Modules.pullback j).obj L))
    {V : W.Opens} (s : Γ(L, V)) (b : Γ(TW, qW ⁻¹ᵁ V ⊓ aW ⁻¹ᵁ V))
    (hUtj : ∀ V' : D.Opens, V' ≤ j ⁻¹ᵁ V →
      qD ⁻¹ᵁ V' ⊓ aD ⁻¹ᵁ V' ≤ tj ⁻¹ᵁ (qW ⁻¹ᵁ V ⊓ aW ⁻¹ᵁ V))
    (hΦ : ∀ (V' : D.Opens) (hV' : V' ≤ j ⁻¹ᵁ V) (U' : TD.Opens) (h1 : U' ≤ aD ⁻¹ᵁ V')
      (h2 : U' ≤ qD ⁻¹ᵁ V') (h3 : U' ≤ tj ⁻¹ᵁ (qW ⁻¹ᵁ V ⊓ aW ⁻¹ᵁ V)),
      Φ.app U' (aD.pullbackSectionsLE _ V' U' h1 (j.pullbackSectionsLE L V V' hV' s)) =
        tj.appLE _ U' h3 b •
          qD.pullbackSectionsLE _ V' U' h2 (j.pullbackSectionsLE L V V' hV' s))
    (Ω : D.Opens) (e : Γ((Scheme.Modules.pullback j).obj L, Ω))
    (zp : Spt ⟶ TD) (yl : Spt ⟶ D) (hzq : zp ≫ qD = yl) (hza : zp ≫ aD = yl)
    (hyΩ : ⊤ ≤ yl ⁻¹ᵁ Ω) (hys : ⊤ ≤ (yl ≫ j) ⁻¹ᵁ L.nonvanishingLocus s)
    (hz : ⊤ ≤ zp ⁻¹ᵁ (qD ⁻¹ᵁ Ω ⊓ aD ⁻¹ᵁ Ω)) :
    ∃ hzU : ⊤ ≤ (zp ≫ tj) ⁻¹ᵁ (qW ⁻¹ᵁ V ⊓ aW ⁻¹ᵁ V),
      zp.pullbackSectionsLE _ (qD ⁻¹ᵁ Ω ⊓ aD ⁻¹ᵁ Ω) ⊤ hz
          (Φ.app _ (aD.pullbackSectionsLE _ Ω _ inf_le_right e)) =
        (zp ≫ tj).appLE _ ⊤ hzU b •
          zp.pullbackSectionsLE _ (qD ⁻¹ᵁ Ω ⊓ aD ⁻¹ᵁ Ω) ⊤ hz
            (qD.pullbackSectionsLE _ Ω _ inf_le_left e) := by
  let M := (Scheme.Modules.pullback j).obj L
  let N : D.Opens := Ω ⊓ j ⁻¹ᵁ L.nonvanishingLocus s
  have hNV : N ≤ j ⁻¹ᵁ V :=
    inf_le_right.trans (Scheme.Hom.preimage_mono j (Scheme.Modules.nonvanishingLocus_le s))
  let s' : Γ(M, N) := j.pullbackSectionsLE L V N hNV s
  have hnv : N ≤ M.nonvanishingLocus s' := by
    rw [Scheme.Hom.nonvanishingLocus_pullbackSectionsLE]
    exact le_inf le_rfl inf_le_right
  have hNΩ : N ≤ Ω := inf_le_left
  obtain ⟨d, hd⟩ := Scheme.Modules.surjective_smul_of_le_nonvanishingLocus hnv
    (M.presheaf.map (homOfLE hNΩ).op e)
  simp only at hd
  let U'' : TD.Opens := qD ⁻¹ᵁ N ⊓ aD ⁻¹ᵁ N
  have hU''le : U'' ≤ qD ⁻¹ᵁ Ω ⊓ aD ⁻¹ᵁ Ω :=
    inf_le_inf (Scheme.Hom.preimage_mono qD hNΩ) (Scheme.Hom.preimage_mono aD hNΩ)
  have hyN : ⊤ ≤ yl ⁻¹ᵁ N := by
    intro p hp
    exact ⟨hyΩ hp, by simpa using hys hp⟩
  have hz'' : ⊤ ≤ zp ⁻¹ᵁ U'' := by
    intro p hp
    exact ⟨top_le_preimage_comp zp qD yl hzq hyN hp, top_le_preimage_comp zp aD yl hza hyN hp⟩
  have h3 : U'' ≤ tj ⁻¹ᵁ (qW ⁻¹ᵁ V ⊓ aW ⁻¹ᵁ V) := hUtj N hNV
  have hzU : ⊤ ≤ (zp ≫ tj) ⁻¹ᵁ (qW ⁻¹ᵁ V ⊓ aW ⁻¹ᵁ V) := by
    intro p hp
    have := h3 (hz'' hp)
    simpa using this
  refine ⟨hzU, ?_⟩
  -- restrict both sides to `U''`
  rw [← Scheme.Hom.pullbackSectionsLE_map zp _ _ ⊤ hz (homOfLE hU''le) hz'',
    ← Scheme.Hom.pullbackSectionsLE_map zp _ _ ⊤ hz (homOfLE hU''le) hz'',
    ← Scheme.Modules.Hom.naturality_apply, Scheme.Hom.presheaf_map_pullbackSectionsLE,
    Scheme.Hom.presheaf_map_pullbackSectionsLE]
  rw [← Scheme.Hom.pullbackSectionsLE_map aD M Ω U'' _ (homOfLE hNΩ) inf_le_right,
    ← Scheme.Hom.pullbackSectionsLE_map qD M Ω U'' _ (homOfLE hNΩ) inf_le_left, ← hd,
    map_smulₛₗ (aD.pullbackSectionsLE M N U'' inf_le_right),
    map_smulₛₗ (qD.pullbackSectionsLE M N U'' inf_le_left), Scheme.Modules.Hom.app_smul,
    hΦ N hNV U'' inf_le_right inf_le_left h3,
    map_smulₛₗ (zp.pullbackSectionsLE ((Scheme.Modules.pullback qD).obj M) U'' ⊤ hz''),
    map_smulₛₗ (zp.pullbackSectionsLE ((Scheme.Modules.pullback qD).obj M) U'' ⊤ hz''),
    map_smulₛₗ (zp.pullbackSectionsLE ((Scheme.Modules.pullback qD).obj M) U'' ⊤ hz''),
    smul_smul, smul_smul]
  congr 1
  rw [mul_comm]
  congr 1
  · rw [appLE_appLE]
  · rw [appLE_appLE, appLE_appLE]
    exact appLE_eq_of_eq (hza.trans hzq.symm) _ _ _ _ _

/-- Transfer of the local scaling law on the deformation blowup to the
hyperplane frame on the exceptional divisor: exactly the section hypothesis
needed for `analyticLinearization_fixed_scalar` at the fixed point. -/
@[blueprint "exceptional_hyperplane_section_hypothesis"]
theorem exceptionalHyperplaneSectionHypothesis
    {X : Over S} {I : X.left.IdealSheafData}
    (g : degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (h : DegenerationHyperplaneClasses g)
    (σ : Z[X,I] ⟶ D̂[X,I])
    (hσ : σ ≫ masterBlowupExceptionalι X I = g.centerComponent) :
    let actW : ModObj (Grp.X T) Wbl[X,I] :=
      letI := g.action
      letI : IsMonHom (Iso.refl (Grp.X T)).hom := show IsMonHom (𝟙 (Grp.X T)) from inferInstance
      ModObj.ofIso (Iso.refl (Grp.X T)) (masterBlowupIso X I)
    letI := actW
    let aW := (ModObj.smul (M := (T).X) (X := Wbl[X,I])).left
    let qW := (snd (T).X Wbl[X,I]).left
    let jOver : D̂[X,I] ⟶ Wbl[X,I] := Over.homMk (E[X,I]).subschemeι rfl
    let L := g.deformationCartier.toInvertibleSheaf.obj
    let iW : L ⟶ 𝟙_ (Wbl[X,I]).left.Modules :=
      eqToHom g.deformationCartier.toInvertibleSheaf_obj ≫ (E[X,I]).sheafι
    letI : SheafOfModules.isInvertible (Wbl[X,I]).left L :=
      inferInstanceAs (SheafOfModules.isInvertible (Wbl[X,I]).left
        g.deformationCartier.toInvertibleSheaf.obj)
    letI := g.exceptionalAction
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint D̂[X,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint D̂[X,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    ∀ (t : ℂˣ) (z : ComplexPoint Z[X,I]),
      let y : ComplexPoint D̂[X,I] := Point.continuousMap σ z
      let x : ComplexPoint Wbl[X,I] := Point.continuousMap jOver y
      let tPoint : ComplexPoint (T).X :=
        toUnit (Over.mk (𝟙 S)) ≫ ClosedPointAction.pointsEquiv.symm t
      let pW : ComplexPoint ((T).X ⊗ Wbl[X,I]) := CartesianMonoidalCategory.lift tPoint x
      ∀ (hfix : t • y = y)
        (V : (Wbl[X,I]).left.Opens) (s : Γ(L, V))
        (b : Γ(((T).X ⊗ Wbl[X,I]).left, qW ⁻¹ᵁ V ⊓ aW ⁻¹ᵁ V))
        (hx : x.underlying ∈ L.nonvanishingLocus s)
        (hlaw : (Scheme.Modules.pullbackObjUnitIso aW).hom.app (qW ⁻¹ᵁ V ⊓ aW ⁻¹ᵁ V)
            (aW.pullbackSectionsLE (𝟙_ (Wbl[X,I]).left.Modules) V
              (qW ⁻¹ᵁ V ⊓ aW ⁻¹ᵁ V) inf_le_right (iW.app V s)) =
          b • (Scheme.Modules.pullbackObjUnitIso qW).hom.app (qW ⁻¹ᵁ V ⊓ aW ⁻¹ᵁ V)
            (qW.pullbackSectionsLE (𝟙_ (Wbl[X,I]).left.Modules) V
              (qW ⁻¹ᵁ V ⊓ aW ⁻¹ᵁ V) inf_le_left (iW.app V s)))
        (heval : ∀ hz : (⊤ : (S).Opens) ≤ pW.left ⁻¹ᵁ (qW ⁻¹ᵁ V ⊓ aW ⁻¹ᵁ V),
          (Scheme.Modules.pullbackObjUnitIso pW.left).hom.app ⊤
              (pW.left.pullbackSectionsLE (𝟙_ ((T).X ⊗ Wbl[X,I]).left.Modules)
                (qW ⁻¹ᵁ V ⊓ aW ⁻¹ᵁ V) ⊤ hz b) =
            (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom (t : ℂ)),
        let zD : ComplexPoint ((T).X ⊗ D̂[X,I]) := CartesianMonoidalCategory.lift tPoint y
        let O1 := (InvertibleSheaf.pullback (E[X,I]).subschemeι).obj
          g.deformationCartier.toInvertibleSheaf
        let aD := (ModObj.smul (M := (T).X) (X := D̂[X,I])).left
        let qD := (snd (T).X D̂[X,I]).left
        let framesD := TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible O1.obj
        let coreD := topologicalLineBundleOnPoints D̂[X,I] O1.obj framesD
        let idxS := coreD.indexAt y
        let idxT := coreD.indexAt (t • y)
        let UD := qD ⁻¹ᵁ framesD.X idxS ⊓ aD ⁻¹ᵁ framesD.X idxT
        let sourceD := qD.pullbackSectionsLE O1.obj (framesD.X idxS) UD inf_le_left
          (Scheme.Modules.trivializationGenerator O1.obj (framesD.iso idxS))
        let targetD := aD.pullbackSectionsLE O1.obj (framesD.X idxT) UD inf_le_right
          (Scheme.Modules.trivializationGenerator O1.obj (framesD.iso idxT))
        ∀ hz : (⊤ : (S).Opens) ≤ zD.left ⁻¹ᵁ UD,
          zD.left.pullbackSectionsLE ((Scheme.Modules.pullback qD).obj O1.obj) UD ⊤ hz
              ((@CoherentLinearizationGeneral.pullbackIso _ _ _ _ _
                g.exceptionalAction _ h.hyperplaneLinearization).hom.app UD targetD) =
            ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom (t : ℂ)) •
              zD.left.pullbackSectionsLE ((Scheme.Modules.pullback qD).obj O1.obj) UD ⊤ hz
                sourceD := by
  intro actW aW qW jOver L iW t z y x tPoint pW hfix V s b hx hlaw heval
    zD O1 aD qD framesD coreD idxS idxT UD sourceD targetD hz
  have : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible (Wbl[X,I]).left L :=
    inferInstanceAs (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible (Wbl[X,I]).left
      g.deformationCartier.toInvertibleSheaf.obj)
  obtain ⟨ha, hq, hiso⟩ := h.hyperplaneLinearization_pullback
  have : Flat qW := inferInstanceAs (Flat (pullback.snd ((T).X.hom) (Wbl[X,I]).hom))
  have hcancel := flatPullbackInclusionSectionCancel (E[X,I]) qW aW L
    g.deformationCartier.toInvertibleSheaf_obj iW rfl _ h.idealLinearization_inclusion
    inf_le_left inf_le_right s b hlaw
  have hyq : zD.left ≫ qD = y.left := by
    have := congrArg CommaMorphism.left (CartesianMonoidalCategory.lift_snd tPoint y)
    simpa only [Over.comp_left] using this
  letI := g.exceptionalAction
  letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint D̂[X,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  have h1 : tPoint = ClosedPointAction.pointsEquiv.symm.toMonoidHom t := by
    show toUnit (Over.mk (𝟙 S)) ≫ _ = _
    rw [show toUnit (Over.mk (𝟙 S)) = 𝟙 (𝟙_ (Over S)) from toUnit_unique _ _]
    exact Category.id_comp _
  have hfix' := hfix
  rw [MulAction.compHom_smul_def, Hom.smul_def, ← h1] at hfix'
  have hya : zD.left ≫ aD = y.left := by
    exact (Over.comp_left _ _).symm.trans (congrArg CommaMorphism.left hfix')
  have hidx : idxT = idxS := congrArg coreD.indexAt hfix
  have hyΩ : ⊤ ≤ y.left ⁻¹ᵁ framesD.X idxS := pointLeft_top_le y (coreD.mem_baseSet_at y)
  have hys : ⊤ ≤ (y.left ≫ (E[X,I]).subschemeι) ⁻¹ᵁ L.nonvanishingLocus s :=
    pointLeft_top_le x hx
  have hlawD := transported_law aW qW aD qD (E[X,I]).subschemeι ((T).X ◁ jOver).left ha hq L _ _
    hiso inf_le_right inf_le_left s b hcancel
  clear_value idxT idxS
  subst hidx
  obtain ⟨hzU, hkey⟩ := frame_eval_of_law aW qW aD qD (E[X,I]).subschemeι ((T).X ◁ jOver).left L
    _ s b (fun V' hV' => inf_preimage_le_preimage ha hq hV') hlawD (framesD.X idxT)
    (Scheme.Modules.trivializationGenerator O1.obj (framesD.iso idxT)) zD.left y.left hyq hya
    hyΩ hys hz
  refine hkey.trans ?_
  congr 1
  have hpW : zD.left ≫ ((T).X ◁ jOver).left = pW.left :=
    (Over.comp_left _ _).symm.trans
      (congrArg CommaMorphism.left (CartesianMonoidalCategory.lift_whiskerLeft tPoint y jOver))
  have hzW : ⊤ ≤ pW.left ⁻¹ᵁ (qW ⁻¹ᵁ V ⊓ aW ⁻¹ᵁ V) := hpW ▸ hzU
  rw [appLE_eq_of_eq hpW _ _ hzU hzW]
  exact (pullbackObjUnitIso_pullbackSectionsLE pW.left _ ⊤ hzW b).symm.trans (heval hzW)

end HodgeAtoms
