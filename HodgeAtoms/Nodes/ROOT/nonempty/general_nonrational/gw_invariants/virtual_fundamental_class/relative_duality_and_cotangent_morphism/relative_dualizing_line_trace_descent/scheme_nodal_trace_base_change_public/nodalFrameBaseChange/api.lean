module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_projective_nodal_trace.koszulChart
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line_public.schemeNodalDualizingDescent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.projective_space_differential_twist
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_projective_nodal_trace.koszulChart

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open Scheme.Modules (derivedAdjunction derivedPullbackComp
  derivedStructureSheaf pullback pullbackComp pullbackCongr pullbackId pullbackObjUnitIso
  pullbackExteriorPowerComparison)
open TauCeti.SymmetricAlgebra (homogeneousSubmodule projToSpec)
open scoped MonoidalCategory

namespace HodgeAtoms

universe u

/-- The chart isomorphism of the nodal dualizing line used by `nodalKoszulFrame`. -/
noncomputable def nodalChartLineIso
    {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M] (c : ℕ)
    {C : Scheme.{u}} (f : C ⟶ Spec (CommRingCat.of R)) [PrestableFamily f]
    (i : C ⟶ Proj (homogeneousSubmodule R M)) [IsClosedImmersion i]
    (hi : i ≫ projToSpec R M = f)
    (hr : IsRegularClosedImmersion i) (hs : SmoothOfRelativeDimension (c + 1) (projToSpec R M))
    (rank : ∀ x : C, ∃ U : C.Opens, x ∈ U ∧
      Nonempty (SheafOfModules.free (R := C.ringCatSheaf.over U) (ULift.{u} (Fin c)) ≅
        i.conormal.obj.over U)) :
    schemeNodalDualizingLine (𝟙 (Spec (CommRingCat.of R))) f f (Category.comp_id f) ≅
      localDeterminantLine (projToSpec R M) i (c + 1) hs (Nat.succ_pos c) hr rank := by
  let S := Spec (CommRingCat.of R)
  let P := Proj (homogeneousSubmodule R M)
  let p := projToSpec R M
  let L := schemeNodalDualizingLine (𝟙 S) f f (Category.comp_id f)
  let chart : LCICurveChart f :=
    { W := C, e := 𝟙 C, etale := inferInstance, P := P, p := p, d := c + 1
      positive := Nat.succ_pos c, smooth := hs, i := i, regular := hr
      comm := hi.trans (Category.id_comp f).symm, conormalRank := rank }
  exact ((pullbackId C).app L).symm ≪≫
    schemeNodalDualizingLine_chartIso (𝟙 S) f f (Category.comp_id f) chart

/-- Unfolding of `nodalChartLineIso` to the pullback identity comparison followed by the chart
isomorphism of the full chart. -/
theorem nodalChartLineIso_eq
    {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M] (c : ℕ)
    {C : Scheme.{u}} (f : C ⟶ Spec (CommRingCat.of R)) [PrestableFamily f]
    (i : C ⟶ Proj (homogeneousSubmodule R M)) [IsClosedImmersion i]
    (hi : i ≫ projToSpec R M = f)
    (hr : IsRegularClosedImmersion i) (hs : SmoothOfRelativeDimension (c + 1) (projToSpec R M))
    (rank : ∀ x : C, ∃ U : C.Opens, x ∈ U ∧
      Nonempty (SheafOfModules.free (R := C.ringCatSheaf.over U) (ULift.{u} (Fin c)) ≅
        i.conormal.obj.over U)) :
    nodalChartLineIso c f i hi hr hs rank =
      let S := Spec (CommRingCat.of R)
      let P := Proj (homogeneousSubmodule R M)
      let p := projToSpec R M
      let L := schemeNodalDualizingLine (𝟙 S) f f (Category.comp_id f)
      let chart : LCICurveChart f :=
        { W := C, e := 𝟙 C, etale := inferInstance, P := P, p := p, d := c + 1
          positive := Nat.succ_pos c, smooth := hs, i := i, regular := hr
          comm := hi.trans (Category.id_comp f).symm, conormalRank := rank }
      ((pullbackId C).app L).symm ≪≫
        schemeNodalDualizingLine_chartIso (𝟙 S) f f (Category.comp_id f) chart := by
  unfold nodalChartLineIso
  rfl

/-- The frame of the top exterior power of the pulled-back relative differentials used by
`nodalKoszulFrame`. -/
noncomputable def nodalFrameD
    {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M] (c : ℕ)
    (b : Module.Basis (ULift.{u} (Fin (c + 1 + 1))) R M)
    {C : Scheme.{u}} (f : C ⟶ Spec (CommRingCat.of R)) [PrestableFamily f]
    (i : C ⟶ Proj (homogeneousSubmodule R M)) [IsClosedImmersion i]
    (hi : i ≫ projToSpec R M = f)
    (hr : IsRegularClosedImmersion i) (hs : SmoothOfRelativeDimension (c + 1) (projToSpec R M))
    (rank : ∀ x : C, ∃ U : C.Opens, x ∈ U ∧
      Nonempty (SheafOfModules.free (R := C.ringCatSheaf.over U) (ULift.{u} (Fin c)) ≅
        i.conormal.obj.over U))
    (A : CommRingCat.{u}) (r : Fin c → A)
    (a : Spec A ⟶ Proj (homogeneousSubmodule R M)) [IsOpenImmersion a]
    (k : Spec (CommRingCat.of (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))) ⟶ C) [Flat k]
    (sq : IsPullback k (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
      (Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))))) i a)
    (t : (pullback a).obj (Proj.twistingSheaf (homogeneousSubmodule R M)
      (-((c + 1 : ℕ) + 1 : ℤ))) ≅ tilde (ModuleCat.of A A))
    (hD : ((SheafOfModules.exteriorPower C.sheaf (c + 1)).obj ((pullback i).obj
      (schemeDifferentialPair (projToSpec R M)).1)).IsQuasicoherent) :
    (pullback k).obj ((SheafOfModules.exteriorPower C.sheaf (c + 1)).obj ((pullback i).obj
      (schemeDifferentialPair (projToSpec R M)).1)) ≅
      𝟙_ (Spec (CommRingCat.of (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r))))).Modules := by
  let n := c + 1
  let S := Spec (CommRingCat.of R)
  let P := Proj (homogeneousSubmodule R M)
  let p := projToSpec R M
  let T := Proj.twistingSheaf (homogeneousSubmodule R M) (-(n + 1 : ℤ))
  let α : (TopCat.Sheaf.pullback CommRingCat p.base).obj S.sheaf ⟶ P.sheaf :=
    ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat p.base).homEquiv
      S.sheaf P.sheaf).symm ⟨p.c⟩
  let Ω : P.Modules := (PresheafOfModules.sheafification (𝟙 P.ringCatSheaf.obj)).obj
    (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials' α.hom)
  let eΩ : (SheafOfModules.exteriorPower P.sheaf n).obj Ω ≅ T :=
    (ExistsUnique.exists (projectiveSpaceDifferentialTwist n b)).choose
  let ideal {A : Type u} [CommRing A] (r : Fin c → A) :=
    Ideal.span (Set.range (dotProductEquiv A (Fin c) r))
  let quotient {A : Type u} [CommRing A] (r : Fin c → A) :=
    Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (ideal r)))
  let D := (SheafOfModules.exteriorPower C.sheaf n).obj ((pullback i).obj Ω)
  letI : D.IsQuasicoherent := hD
  let χ := (pullbackExteriorPowerComparison i n).app Ω
  let hχ : IsIso χ := inferInstance
  let B := A ⧸ ideal r
  let Y := Spec (CommRingCat.of B)
  let q := quotient r
  exact (pullback k).mapIso ((@asIso _ _ _ _ χ hχ).symm ≪≫ (pullback i).mapIso eΩ) ≪≫
    (pullbackComp k i).app T ≪≫ (pullbackCongr sq.w).app T ≪≫
    ((pullbackComp q a).app T).symm ≪≫
    (pullback q).mapIso (t ≪≫ tildeSelf) ≪≫ pullbackObjUnitIso q

/-- Unfolding of `nodalKoszulFrame` into the chart line isomorphism, the affine local
determinant identification with frame `nodalFrameD`, and the structure-sheaf tail. -/
theorem nodalKoszulFrame_eq
    {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M] (c : ℕ)
    (b : Module.Basis (ULift.{u} (Fin (c + 1 + 1))) R M)
    {C : Scheme.{u}} (f : C ⟶ Spec (CommRingCat.of R)) [PrestableFamily f]
    (i : C ⟶ Proj (homogeneousSubmodule R M)) [IsClosedImmersion i]
    (hi : i ≫ projToSpec R M = f)
    (hr : IsRegularClosedImmersion i) (hs : SmoothOfRelativeDimension (c + 1) (projToSpec R M))
    (rank : ∀ x : C, ∃ U : C.Opens, x ∈ U ∧
      Nonempty (SheafOfModules.free (R := C.ringCatSheaf.over U) (ULift.{u} (Fin c)) ≅
        i.conormal.obj.over U))
    (A : CommRingCat.{u}) (r : Fin c → A) (a : Spec A ⟶ Proj (homogeneousSubmodule R M))
    [IsOpenImmersion a]
    (k : Spec (CommRingCat.of (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))) ⟶ C)
    [Flat k] (sq : IsPullback k (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
      (Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))))) i a)
    (eE : (pullback k).obj ((SheafOfModules.exteriorPower C.sheaf c).obj i.conormal.obj) ≅ 𝟙_ _)
    (t : (pullback a).obj (Proj.twistingSheaf (homogeneousSubmodule R M)
      (-((c + 1 : ℕ) + 1 : ℤ))) ≅ tilde (ModuleCat.of A A))
    (hD : ((SheafOfModules.exteriorPower C.sheaf (c + 1)).obj ((pullback i).obj
      (schemeDifferentialPair (projToSpec R M)).1)).IsQuasicoherent) :
    nodalKoszulFrame c b f i hi hr hs rank A r a k sq eE t hD =
      letI : ((SheafOfModules.exteriorPower C.sheaf (c + 1)).obj ((pullback i).obj
        ((PresheafOfModules.sheafification (𝟙 (Proj (homogeneousSubmodule R M)).ringCatSheaf.obj)).obj
          (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials'
            (((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat (projToSpec R M).base).homEquiv
              (Spec (CommRingCat.of R)).sheaf (Proj (homogeneousSubmodule R M)).sheaf).symm
                ⟨(projToSpec R M).c⟩).hom)))).IsQuasicoherent := hD
      (pullback k).mapIso (nodalChartLineIso c f i hi hr hs rank) ≪≫
        affineLocalDeterminantIdentification (projToSpec R M) i (c + 1) hs (Nat.succ_pos c) hr rank
          k (𝟙_ (Spec (CommRingCat.of
            (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r))))).Modules)
          (𝟙_ (Spec (CommRingCat.of
            (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r))))).Modules)
          (nodalFrameD c b f i hi hr hs rank A r a k sq t hD) eE ≪≫
        MonoidalCategory.tensorIso (Iso.refl _) (MonoidalClosed.unitNatIso.app _).symm ≪≫
        MonoidalCategory.rightUnitor _ ≪≫ tildeSelf.symm ≪≫
        (tilde.functor (CommRingCat.of
          (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r))))).mapIso
          (ULift.moduleEquiv.toModuleIso :
            ModuleCat.of (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))
              (ULift.{u} (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))) ≅
            ModuleCat.of (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))
              (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))).symm := by
  unfold nodalKoszulFrame nodalChartLineIso nodalFrameD
  rfl

end HodgeAtoms
